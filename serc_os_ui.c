/*
 * =============================================================================
 * FILE        : serc_os_ui.c
 * PROJECT     : Mini-OS for Smart Emergency Response Center (SERC)
 * COURSE      : CS 225 — Introduction to Operating Systems
 * UNIVERSITY  : Copperbelt University | Dr. Derrick Ntalasha
 *
 * COMPILE     : gcc serc_os_ui.c -o serc_os_ui -lrt -lpthread -lm -lncurses -std=c99
 * INSTALL DEP : sudo apt install libncurses5-dev
 * RUN         : ./serc_os_ui
 *
 * UI FEATURES :
 *   - Full colour terminal dashboard
 *   - Real-time process table with state highlighting
 *   - Step-by-step CPU scheduling simulation with live Gantt bar
 *   - Visual memory map with usage bar
 *   - Popup input dialogs
 *   - Scrollable log viewer
 *   - Arrow key + number key navigation
 * =============================================================================
 */

#define _POSIX_C_SOURCE 200809L
#define _DEFAULT_SOURCE

/* ── Standard includes ─────────────────────────────────────────────────────── */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <errno.h>
#include <limits.h>
#include <stdarg.h>
#include <sys/stat.h>
#include <unistd.h>
#include <fcntl.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <sys/mman.h>
#include <mqueue.h>
#include <ncurses.h>

/* ═══════════════════════════════════════════════════════════════════════════════
 * PART 1 — CONSTANTS AND DATA STRUCTURES
 * ═══════════════════════════════════════════════════════════════════════════════ */

/* OS constants */
#define MAX_PROCESSES  20
#define MAX_NAME_LEN   50
#define MAX_MEM_BLOCKS 50
#define MAX_GANTT      500
#define MAX_PROC       10
#define MAX_RES        4

/* UI layout */
#define SIDEBAR_W      22
#define HEADER_H        3
#define STATUS_H        2
#define MIN_COLS       90
#define MIN_LINES      28

/* ncurses colour pairs */
#define CP_HEADER      1   /* white on navy              */
#define CP_SIDEBAR     2   /* cyan on dark blue          */
#define CP_MENU_SEL    3   /* black on cyan (selected)   */
#define CP_NORMAL      4   /* white on black             */
#define CP_READY       5   /* green on black             */
#define CP_RUNNING     6   /* black on cyan (row hi-lit) */
#define CP_WAITING     7   /* yellow on black            */
#define CP_TERMINATED  8   /* red on black               */
#define CP_NEW         9   /* white on black             */
#define CP_SUCCESS     10  /* bright green on black      */
#define CP_ERROR       11  /* bright red on black        */
#define CP_WARNING     12  /* yellow on black            */
#define CP_ACCENT      13  /* cyan on black              */
#define CP_MEM_USED    14  /* black on blue              */
#define CP_MEM_FREE    15  /* black on green             */
#define CP_STATUS      16  /* black on white             */
#define CP_TITLE       17  /* bold cyan on black         */
#define CP_BORDER      18  /* blue on black              */
#define CP_BUTTON      19  /* black on white             */
#define CP_BUTTON_SEL  20  /* black on cyan              */

/* Screen identifiers */
#define SCR_DASHBOARD   0
#define SCR_PROCESSES   1
#define SCR_SCHEDULING  2
#define SCR_MEMORY      3
#define SCR_IPC         4
#define SCR_DEADLOCK    5
#define SCR_LOGS        6

/* Process state */
typedef enum { NEW=0, READY=1, RUNNING=2, WAITING=3, TERMINATED=4 } ProcessState;

/* Process Control Block */
typedef struct {
    int           pid;
    char          name[MAX_NAME_LEN];
    ProcessState  state;
    int           priority;
    int           burst_time;
    int           arrival_time;
    int           remaining_time;
    int           waiting_time;
    int           turnaround_time;
    int           memory_required;
    int           memory_allocated;
    int           start_time;
    int           finish_time;
} PCB;

/* Gantt chart entry */
typedef struct { int pid, start, end; } GanttEntry;

/* Scheduling metrics */
typedef struct {
    float avg_waiting_time;
    float avg_turnaround_time;
    float cpu_utilization;
    int   total_idle_time;
    int   total_time;
} SchedulingMetrics;

/* Memory block */
typedef enum { FREE_BLOCK=0, ALLOCATED_BLOCK=1 } BlockStatus;
typedef struct {
    int         block_id;
    int         start_address;
    int         size;
    BlockStatus status;
    int         pid;
    char        proc_name[MAX_NAME_LEN];
} MemoryBlock;

/* Banker's Algorithm state */
typedef struct {
    int n_proc, n_res;
    int available[MAX_RES];
    int max_demand[MAX_PROC][MAX_RES];
    int allocated[MAX_PROC][MAX_RES];
    int need[MAX_PROC][MAX_RES];
    char proc_names[MAX_PROC][50];
} BankerState;

/* Simulation state (step-by-step scheduler) */
typedef struct {
    int algorithm;          /* 0=FCFS 1=SJF 2=PRI 3=RR  */
    int quantum;
    int current_time;
    int running_idx;        /* index into process_table  */
    int completed;
    int done[MAX_PROCESSES];
    int gantt_pid[MAX_GANTT];
    int gantt_time[MAX_GANTT + 1];
    int gantt_len;
    /* Round Robin queue */
    int rr_queue[MAX_PROCESSES * 100];
    int rr_head, rr_tail;
    int in_queue[MAX_PROCESSES];
    int time_in_slot;
    int running;            /* 1 = active simulation     */
    int finished;
    SchedulingMetrics metrics;
} SimState;

/* ═══════════════════════════════════════════════════════════════════════════════
 * PART 2 — GLOBAL STATE
 * ═══════════════════════════════════════════════════════════════════════════════ */

/* OS globals */
static PCB          process_table[MAX_PROCESSES];
static int          process_count = 0;
static int          next_pid      = 1;
static MemoryBlock  mem_blocks[MAX_MEM_BLOCKS];
static int          num_blocks    = 0;
static int          total_memory  = 0;
static BankerState  banker;

/* UI globals */
static WINDOW      *win_header;
static WINDOW      *win_sidebar;
static WINDOW      *win_content;
static WINDOW      *win_status;
static int          current_screen  = SCR_DASHBOARD;
static int          menu_cursor     = 0;
static char         status_msg[256] = "Ready.";
static char         status_err[256] = "";
static SimState     sim;

/* Log buffer for display */
#define LOG_BUF_LINES 200
static char  log_buffer[LOG_BUF_LINES][128];
static int   log_count  = 0;
static int   log_scroll = 0;

/* Log dir */
#define LOG_DIR "logs"

/* ═══════════════════════════════════════════════════════════════════════════════
 * PART 3 — OS LOGIC (output → status_msg / log_buffer instead of printf)
 * ═══════════════════════════════════════════════════════════════════════════════ */

static void set_status(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(status_msg, sizeof(status_msg), fmt, ap);
    va_end(ap);
}

static void set_error(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(status_err, sizeof(status_err), fmt, ap);
    va_end(ap);
    status_msg[0] = '\0';
}

static void push_log(const char *fmt, ...) {
    if (log_count >= LOG_BUF_LINES) {
        /* Scroll — drop oldest line */
        memmove(log_buffer[0], log_buffer[1],
                sizeof(log_buffer[0]) * (LOG_BUF_LINES - 1));
        log_count = LOG_BUF_LINES - 1;
    }
    va_list ap;
    va_start(ap, fmt);
    /* Prepend timestamp */
    time_t now = time(NULL);
    struct tm *t = localtime(&now);
    char ts[20];
    strftime(ts, sizeof(ts), "%H:%M:%S", t);
    char msg[100];
    vsnprintf(msg, sizeof(msg), fmt, ap);
    va_end(ap);
    snprintf(log_buffer[log_count++], 128, "[%s] %s", ts, msg);
    log_scroll = log_count; /* auto-scroll to bottom */
}

/* ── String helpers ───────────────────────────────────────────────────────── */
static const char *state_str(ProcessState s) {
    switch (s) {
        case NEW:        return "NEW";
        case READY:      return "READY";
        case RUNNING:    return "RUNNING";
        case WAITING:    return "WAITING";
        case TERMINATED: return "TERMINATED";
        default:         return "???";
    }
}
static int state_color(ProcessState s) {
    switch (s) {
        case NEW:        return CP_NEW;
        case READY:      return CP_READY;
        case RUNNING:    return CP_RUNNING;
        case WAITING:    return CP_WARNING;
        case TERMINATED: return CP_TERMINATED;
        default:         return CP_NORMAL;
    }
}
static const char *prio_str(int p) {
    switch (p) {
        case 1: return "CRITICAL";
        case 2: return "HIGH";
        case 3: return "MEDIUM";
        case 4: return "LOW";
        case 5: return "ROUTINE";
        default: return "???";
    }
}

/* ── Process Management ───────────────────────────────────────────────────── */
static void init_process_manager(void) {
    memset(process_table, 0, sizeof(process_table));
    process_count = 0;
    next_pid      = 1;
    push_log("Process Manager initialised (max %d)", MAX_PROCESSES);
}

static PCB *create_process(const char *name, int priority,
                            int burst_time, int arrival_time,
                            int memory_required) {
    if (process_count >= MAX_PROCESSES) {
        set_error("Process table full!"); return NULL;
    }
    if (priority < 1 || priority > 5) {
        set_error("Priority must be 1-5"); return NULL;
    }
    if (burst_time <= 0) {
        set_error("Burst time must be > 0"); return NULL;
    }
    PCB *p               = &process_table[process_count++];
    p->pid               = next_pid++;
    strncpy(p->name, name, MAX_NAME_LEN - 1);
    p->name[MAX_NAME_LEN - 1] = '\0';
    p->state             = READY;
    p->priority          = priority;
    p->burst_time        = burst_time;
    p->arrival_time      = arrival_time;
    p->remaining_time    = burst_time;
    p->waiting_time      = 0;
    p->turnaround_time   = 0;
    p->memory_required   = memory_required;
    p->memory_allocated  = 0;
    p->start_time        = -1;
    p->finish_time       = -1;
    set_status("Created PID=%d '%s' (P%d, %dms)", p->pid, p->name, priority, burst_time);
    push_log("Created PID=%d '%s' priority=%s burst=%dms", p->pid, p->name, prio_str(priority), burst_time);
    return p;
}

static void terminate_process(int pid) {
    for (int i = 0; i < process_count; i++) {
        if (process_table[i].pid == pid) {
            process_table[i].state          = TERMINATED;
            process_table[i].remaining_time = 0;
            set_status("PID=%d '%s' terminated", pid, process_table[i].name);
            push_log("Terminated PID=%d '%s'", pid, process_table[i].name);
            return;
        }
    }
    set_error("PID=%d not found", pid);
}

static void suspend_process(int pid) {
    for (int i = 0; i < process_count; i++) {
        if (process_table[i].pid == pid) {
            PCB *p = &process_table[i];
            if (p->state == NEW || p->state == TERMINATED) {
                set_error("Cannot suspend PID=%d (state=%s)", pid, state_str(p->state));
                return;
            }
            p->state = WAITING;
            set_status("PID=%d '%s' → WAITING", pid, p->name);
            push_log("Suspended PID=%d '%s'", pid, p->name);
            return;
        }
    }
    set_error("PID=%d not found", pid);
}

static void resume_process(int pid) {
    for (int i = 0; i < process_count; i++) {
        if (process_table[i].pid == pid) {
            PCB *p = &process_table[i];
            if (p->state != WAITING) {
                set_error("PID=%d is not WAITING", pid);
                return;
            }
            p->state = READY;
            set_status("PID=%d '%s' → READY", pid, p->name);
            push_log("Resumed PID=%d '%s'", pid, p->name);
            return;
        }
    }
    set_error("PID=%d not found", pid);
}

static void reset_process_metrics(void) {
    for (int i = 0; i < process_count; i++) {
        PCB *p         = &process_table[i];
        p->remaining_time  = p->burst_time;
        p->waiting_time    = 0;
        p->turnaround_time = 0;
        p->start_time      = -1;
        p->finish_time     = -1;
        if (p->state == TERMINATED) p->state = READY;
    }
}

static void load_demo_processes(void) {
    process_count = 0; next_pid = 1;
    create_process("Ambulance Dispatch",    1, 10, 0, 64);
    create_process("Fire Alert Processing", 2, 20, 2, 128);
    create_process("Police Coordination",   3, 15, 4, 96);
    create_process("Medical Record Update", 4,  8, 1, 32);
    create_process("System Status Report",  5,  5, 3, 16);
    set_status("5 demo processes loaded");
    push_log("Demo processes loaded (5 processes)");
}

/* ── Memory Management ────────────────────────────────────────────────────── */
static void init_memory_manager(int total_kb) {
    total_memory = total_kb;
    memset(mem_blocks, 0, sizeof(mem_blocks));
    num_blocks                  = 1;
    mem_blocks[0].block_id      = 0;
    mem_blocks[0].start_address = 0;
    mem_blocks[0].size          = total_kb;
    mem_blocks[0].status        = FREE_BLOCK;
    mem_blocks[0].pid           = -1;
    push_log("Memory Manager init: %dKB", total_kb);
}

static void split_block(int idx, int needed, int pid, const char *name) {
    int leftover = mem_blocks[idx].size - needed;
    if (leftover > 0) {
        for (int i = num_blocks; i > idx + 1; i--) mem_blocks[i] = mem_blocks[i-1];
        num_blocks++;
        mem_blocks[idx+1].block_id      = idx + 1;
        mem_blocks[idx+1].start_address = mem_blocks[idx].start_address + needed;
        mem_blocks[idx+1].size          = leftover;
        mem_blocks[idx+1].status        = FREE_BLOCK;
        mem_blocks[idx+1].pid           = -1;
        strcpy(mem_blocks[idx+1].proc_name, "");
    }
    mem_blocks[idx].size   = needed;
    mem_blocks[idx].status = ALLOCATED_BLOCK;
    mem_blocks[idx].pid    = pid;
    strncpy(mem_blocks[idx].proc_name, name, MAX_NAME_LEN - 1);
    for (int i = 0; i < num_blocks; i++) mem_blocks[i].block_id = i;
}

static int first_fit_allocate(int pid, const char *name, int size_kb) {
    for (int i = 0; i < num_blocks; i++) {
        if (mem_blocks[i].status == FREE_BLOCK && mem_blocks[i].size >= size_kb) {
            split_block(i, size_kb, pid, name);
            set_status("First Fit: PID=%d '%s' %dKB @ addr %d",
                       pid, name, size_kb, mem_blocks[i].start_address);
            push_log("First Fit alloc: PID=%d '%s' %dKB", pid, name, size_kb);
            return 1;
        }
    }
    set_error("First Fit FAILED: no block for %dKB", size_kb); return 0;
}

static int best_fit_allocate(int pid, const char *name, int size_kb) {
    int best = -1, bs = total_memory + 1;
    for (int i = 0; i < num_blocks; i++)
        if (mem_blocks[i].status == FREE_BLOCK && mem_blocks[i].size >= size_kb &&
            mem_blocks[i].size < bs) { bs = mem_blocks[i].size; best = i; }
    if (best == -1) { set_error("Best Fit FAILED"); return 0; }
    split_block(best, size_kb, pid, name);
    set_status("Best Fit: PID=%d '%s' %dKB @ addr %d",
               pid, name, size_kb, mem_blocks[best].start_address);
    push_log("Best Fit alloc: PID=%d '%s' %dKB", pid, name, size_kb);
    return 1;
}

static int worst_fit_allocate(int pid, const char *name, int size_kb) {
    int worst = -1, ws = -1;
    for (int i = 0; i < num_blocks; i++)
        if (mem_blocks[i].status == FREE_BLOCK && mem_blocks[i].size >= size_kb &&
            mem_blocks[i].size > ws) { ws = mem_blocks[i].size; worst = i; }
    if (worst == -1) { set_error("Worst Fit FAILED"); return 0; }
    split_block(worst, size_kb, pid, name);
    set_status("Worst Fit: PID=%d '%s' %dKB @ addr %d",
               pid, name, size_kb, mem_blocks[worst].start_address);
    push_log("Worst Fit alloc: PID=%d '%s' %dKB", pid, name, size_kb);
    return 1;
}

static void deallocate_memory(int pid) {
    int found = 0;
    for (int i = 0; i < num_blocks; i++) {
        if (mem_blocks[i].pid == pid) {
            mem_blocks[i].status = FREE_BLOCK;
            mem_blocks[i].pid    = -1;
            strcpy(mem_blocks[i].proc_name, "");
            found = 1;
        }
    }
    if (!found) { set_error("No memory block for PID=%d", pid); return; }
    /* Coalesce */
    for (int i = 0; i < num_blocks - 1; ) {
        if (mem_blocks[i].status == FREE_BLOCK && mem_blocks[i+1].status == FREE_BLOCK) {
            mem_blocks[i].size += mem_blocks[i+1].size;
            for (int j = i+1; j < num_blocks-1; j++) mem_blocks[j] = mem_blocks[j+1];
            num_blocks--;
        } else { i++; }
    }
    for (int i = 0; i < num_blocks; i++) mem_blocks[i].block_id = i;
    set_status("Freed memory for PID=%d (blocks coalesced)", pid);
    push_log("Deallocated memory PID=%d", pid);
}

static int get_free_memory(void) {
    int f = 0;
    for (int i = 0; i < num_blocks; i++)
        if (mem_blocks[i].status == FREE_BLOCK) f += mem_blocks[i].size;
    return f;
}

static float get_fragmentation(void) {
    int tf = get_free_memory();
    if (tf == 0) return 0.0f;
    int lf = 0;
    for (int i = 0; i < num_blocks; i++)
        if (mem_blocks[i].status == FREE_BLOCK && mem_blocks[i].size > lf)
            lf = mem_blocks[i].size;
    return (1.0f - (float)lf / tf) * 100.0f;
}

/* ── CPU Scheduling helpers ───────────────────────────────────────────────── */
static void copy_processes(PCB dest[], const PCB src[], int n) {
    for (int i = 0; i < n; i++) {
        dest[i]                 = src[i];
        dest[i].remaining_time  = src[i].burst_time;
        dest[i].waiting_time    = 0;
        dest[i].turnaround_time = 0;
        dest[i].start_time      = -1;
        dest[i].finish_time     = -1;
    }
}

static SchedulingMetrics build_metrics(PCB p[], int n, int total, int idle) {
    SchedulingMetrics m;
    float wt = 0, tat = 0;
    for (int i = 0; i < n; i++) { wt += p[i].waiting_time; tat += p[i].turnaround_time; }
    m.avg_waiting_time    = wt  / n;
    m.avg_turnaround_time = tat / n;
    m.total_time          = total;
    m.total_idle_time     = idle;
    m.cpu_utilization     = total > 0 ? (float)(total - idle) / total * 100.0f : 0.0f;
    return m;
}

/* ── Banker's Algorithm ───────────────────────────────────────────────────── */
static void init_default_banker(void) {
    int avail[MAX_RES]           = {3, 3, 2, 2};
    int maxd[MAX_PROC][MAX_RES]  = {{7,5,3,2},{3,2,2,2},{9,0,2,2},{2,2,2,1},{4,3,3,2}};
    int alloc[MAX_PROC][MAX_RES] = {{0,1,0,0},{2,0,0,0},{3,0,2,0},{2,1,1,0},{0,0,2,0}};
    const char *names[]          = {"MajorIncidentCoord","AmbulanceDispatch",
                                    "FireOps","PoliceCommand","MultiAgencyResp"};
    banker.n_proc = 5; banker.n_res = 4;
    for (int r = 0; r < 4; r++) banker.available[r] = avail[r];
    for (int i = 0; i < 5; i++) {
        strncpy(banker.proc_names[i], names[i], 49);
        for (int r = 0; r < 4; r++) {
            banker.max_demand[i][r] = maxd[i][r];
            banker.allocated[i][r]  = alloc[i][r];
            banker.need[i][r]       = maxd[i][r] - alloc[i][r];
        }
    }
    push_log("Banker's state initialised (5 processes, 4 resources)");
}

static int is_safe_state(int safe_seq[], int *seq_len) {
    int work[MAX_RES], finish[MAX_PROC];
    memcpy(work, banker.available, sizeof(int) * banker.n_res);
    memset(finish, 0, sizeof(finish));
    *seq_len = 0;
    int progress = 1;
    while (progress) {
        progress = 0;
        for (int i = 0; i < banker.n_proc; i++) {
            if (finish[i]) continue;
            int ok = 1;
            for (int r = 0; r < banker.n_res; r++)
                if (banker.need[i][r] > work[r]) { ok = 0; break; }
            if (ok) {
                for (int r = 0; r < banker.n_res; r++) work[r] += banker.allocated[i][r];
                finish[i] = 1; safe_seq[(*seq_len)++] = i; progress = 1;
            }
        }
    }
    for (int i = 0; i < banker.n_proc; i++) if (!finish[i]) return 0;
    return 1;
}

static int request_resources(int pi, int req[], char *result_msg, int msg_sz) {
    for (int r = 0; r < banker.n_res; r++)
        if (req[r] > banker.need[pi][r]) {
            snprintf(result_msg, msg_sz, "DENIED: Exceeds declared need");
            return 0;
        }
    for (int r = 0; r < banker.n_res; r++)
        if (req[r] > banker.available[r]) {
            snprintf(result_msg, msg_sz, "DENIED: Insufficient resources");
            return 0;
        }
    for (int r = 0; r < banker.n_res; r++) {
        banker.available[r]     -= req[r];
        banker.allocated[pi][r] += req[r];
        banker.need[pi][r]      -= req[r];
    }
    int seq[MAX_PROC]; int len;
    if (is_safe_state(seq, &len)) {
        snprintf(result_msg, msg_sz, "GRANTED — state is SAFE");
        push_log("Resource GRANTED to '%s'", banker.proc_names[pi]);
        return 1;
    } else {
        for (int r = 0; r < banker.n_res; r++) {
            banker.available[r]     += req[r];
            banker.allocated[pi][r] -= req[r];
            banker.need[pi][r]      += req[r];
        }
        snprintf(result_msg, msg_sz, "DENIED — would be UNSAFE (deadlock risk)");
        push_log("Resource DENIED to '%s' (unsafe)", banker.proc_names[pi]);
        return 0;
    }
}

static void release_resources(int pi, int rel[]) {
    for (int r = 0; r < banker.n_res; r++) {
        banker.allocated[pi][r] -= rel[r];
        banker.need[pi][r]      += rel[r];
        banker.available[r]     += rel[r];
    }
    set_status("Resources released by '%s'", banker.proc_names[pi]);
    push_log("Resources released by '%s'", banker.proc_names[pi]);
}

/* ── Logging ──────────────────────────────────────────────────────────────── */
static void init_file_manager(void) {
    mkdir(LOG_DIR, 0755);
    push_log("File Manager initialised (logs/)");
}

/* ═══════════════════════════════════════════════════════════════════════════════
 * PART 4 — STEP-BY-STEP SIMULATION ENGINE
 * ═══════════════════════════════════════════════════════════════════════════════ */

static void sim_init(int algorithm, int quantum) {
    memset(&sim, 0, sizeof(sim));
    sim.algorithm   = algorithm;
    sim.quantum     = (quantum > 0) ? quantum : 1;
    sim.current_time = 0;
    sim.running_idx  = -1;
    sim.completed    = 0;
    sim.gantt_time[0]= 0;
    sim.gantt_len    = 0;
    sim.rr_head      = 0;
    sim.rr_tail      = 0;
    sim.time_in_slot = 0;
    sim.running      = 1;
    sim.finished     = 0;

    /* Reset process metrics */
    reset_process_metrics();

    /* Pre-enqueue arrivals at time 0 for RR */
    if (algorithm == 3) {
        for (int i = 0; i < process_count; i++)
            if (process_table[i].arrival_time == 0) {
                sim.rr_queue[sim.rr_tail++] = i;
                sim.in_queue[i] = 1;
            }
    }
    push_log("Simulation started: %s",
             algorithm == 0 ? "FCFS" : algorithm == 1 ? "SJF" :
             algorithm == 2 ? "Priority" : "Round Robin");
}

/* Advance simulation by one time unit. Returns 1 if still running, 0 if done */
static int sim_step(void) {
    if (sim.finished || !sim.running) return 0;
    if (sim.completed >= process_count) {
        sim.finished = 1;
        /* Compute final metrics */
        float wt = 0, tat = 0;
        for (int i = 0; i < process_count; i++) {
            wt  += process_table[i].waiting_time;
            tat += process_table[i].turnaround_time;
        }
        sim.metrics.avg_waiting_time    = wt  / process_count;
        sim.metrics.avg_turnaround_time = tat / process_count;
        sim.metrics.total_time          = sim.current_time;
        sim.metrics.cpu_utilization     = 100.0f;
        push_log("Simulation complete: AvgWT=%.1f AvgTAT=%.1f",
                 sim.metrics.avg_waiting_time, sim.metrics.avg_turnaround_time);
        return 0;
    }

    int n   = process_count;
    int ct  = sim.current_time;
    int idx = -1;

    if (sim.algorithm == 0 || sim.algorithm == 1 || sim.algorithm == 2) {
        /* Non-preemptive: if we have a running process, keep running it */
        if (sim.running_idx >= 0) {
            idx = sim.running_idx;
        } else {
            /* Pick next process */
            int best = INT_MAX;
            for (int i = 0; i < n; i++) {
                if (process_table[i].state != READY) continue;
                if (process_table[i].arrival_time > ct) continue;
                int key = (sim.algorithm == 0) ? process_table[i].arrival_time :
                          (sim.algorithm == 1) ? process_table[i].burst_time :
                                                 process_table[i].priority;
                if (key < best) { best = key; idx = i; }
            }
            if (idx == -1) {
                /* CPU idle — advance time to next arrival */
                int na = INT_MAX;
                for (int i = 0; i < n; i++)
                    if (process_table[i].state == READY && process_table[i].arrival_time < na)
                        na = process_table[i].arrival_time;
                if (na == INT_MAX) { sim.finished = 1; return 0; }
                sim.current_time = na;
                return 1;
            }
            /* Starting process */
            if (process_table[idx].start_time == -1)
                process_table[idx].start_time = ct;
            process_table[idx].state       = RUNNING;
            process_table[idx].waiting_time = ct - process_table[idx].arrival_time;
            sim.running_idx = idx;
            /* Start gantt entry */
            if (sim.gantt_len < MAX_GANTT)
                sim.gantt_pid[sim.gantt_len] = process_table[idx].pid;
        }

        /* Execute 1 unit */
        process_table[idx].remaining_time--;
        sim.current_time++;

        if (process_table[idx].remaining_time == 0) {
            process_table[idx].finish_time     = sim.current_time;
            process_table[idx].turnaround_time = sim.current_time - process_table[idx].arrival_time;
            process_table[idx].state           = TERMINATED;
            if (sim.gantt_len < MAX_GANTT) {
                sim.gantt_time[sim.gantt_len] = process_table[idx].start_time;
                sim.gantt_time[sim.gantt_len + 1] = sim.current_time;
                sim.gantt_len++;
            }
            sim.running_idx = -1;
            sim.completed++;
        }

    } else {
        /* Round Robin */
        /* Enqueue newly arrived processes */
        for (int i = 0; i < n; i++)
            if (!sim.in_queue[i] && process_table[i].state == READY &&
                process_table[i].arrival_time <= ct) {
                sim.rr_queue[sim.rr_tail++] = i;
                sim.in_queue[i] = 1;
            }

        if (sim.rr_head == sim.rr_tail) {
            /* Queue empty */
            int na = INT_MAX;
            for (int i = 0; i < n; i++)
                if (process_table[i].state == READY && process_table[i].arrival_time < na)
                    na = process_table[i].arrival_time;
            if (na == INT_MAX) { sim.finished = 1; return 0; }
            sim.current_time = na; return 1;
        }

        idx = sim.rr_queue[sim.rr_head];
        if (process_table[idx].start_time == -1)
            process_table[idx].start_time = ct;
        process_table[idx].state = RUNNING;
        sim.running_idx = idx;

        process_table[idx].remaining_time--;
        sim.time_in_slot++;
        sim.current_time++;

        /* Enqueue new arrivals */
        for (int i = 0; i < n; i++)
            if (!sim.in_queue[i] && process_table[i].state == READY &&
                process_table[i].arrival_time <= sim.current_time) {
                sim.rr_queue[sim.rr_tail++] = i;
                sim.in_queue[i] = 1;
            }

        if (process_table[idx].remaining_time == 0) {
            process_table[idx].finish_time     = sim.current_time;
            process_table[idx].turnaround_time = sim.current_time - process_table[idx].arrival_time;
            process_table[idx].waiting_time    = process_table[idx].turnaround_time - process_table[idx].burst_time;
            process_table[idx].state           = TERMINATED;
            sim.rr_head++;
            sim.time_in_slot = 0;
            sim.running_idx  = -1;
            sim.completed++;
        } else if (sim.time_in_slot >= sim.quantum) {
            /* Preempt */
            process_table[idx].state = READY;
            sim.rr_queue[sim.rr_tail++] = idx;
            sim.rr_head++;
            sim.time_in_slot = 0;
            sim.running_idx  = -1;
        }
    }
    return 1;
}

/* ═══════════════════════════════════════════════════════════════════════════════
 * PART 5 — NCURSES UI HELPERS
 * ═══════════════════════════════════════════════════════════════════════════════ */

static void init_colors(void) {
    start_color();
    use_default_colors();
    init_pair(CP_HEADER,     COLOR_WHITE,   COLOR_BLUE);
    init_pair(CP_SIDEBAR,    COLOR_CYAN,    COLOR_BLUE);
    init_pair(CP_MENU_SEL,   COLOR_BLACK,   COLOR_CYAN);
    init_pair(CP_NORMAL,     COLOR_WHITE,   COLOR_BLACK);
    init_pair(CP_READY,      COLOR_GREEN,   COLOR_BLACK);
    init_pair(CP_RUNNING,    COLOR_BLACK,   COLOR_CYAN);
    init_pair(CP_WAITING,    COLOR_YELLOW,  COLOR_BLACK);
    init_pair(CP_TERMINATED, COLOR_RED,     COLOR_BLACK);
    init_pair(CP_NEW,        COLOR_WHITE,   COLOR_BLACK);
    init_pair(CP_SUCCESS,    COLOR_GREEN,   COLOR_BLACK);
    init_pair(CP_ERROR,      COLOR_RED,     COLOR_BLACK);
    init_pair(CP_WARNING,    COLOR_YELLOW,  COLOR_BLACK);
    init_pair(CP_ACCENT,     COLOR_CYAN,    COLOR_BLACK);
    init_pair(CP_MEM_USED,   COLOR_WHITE,   COLOR_BLUE);
    init_pair(CP_MEM_FREE,   COLOR_BLACK,   COLOR_GREEN);
    init_pair(CP_STATUS,     COLOR_BLACK,   COLOR_WHITE);
    init_pair(CP_TITLE,      COLOR_CYAN,    COLOR_BLACK);
    init_pair(CP_BORDER,     COLOR_BLUE,    COLOR_BLACK);
    init_pair(CP_BUTTON,     COLOR_BLACK,   COLOR_WHITE);
    init_pair(CP_BUTTON_SEL, COLOR_BLACK,   COLOR_CYAN);
}

static void create_windows(void) {
    int rows = LINES, cols = COLS;
    /* header: 3 rows full width */
    win_header  = newwin(HEADER_H, cols, 0, 0);
    /* sidebar: from row 3, left SIDEBAR_W cols, height = rows-HEADER_H-STATUS_H */
    win_sidebar = newwin(rows - HEADER_H - STATUS_H, SIDEBAR_W, HEADER_H, 0);
    /* content: remaining area */
    win_content = newwin(rows - HEADER_H - STATUS_H, cols - SIDEBAR_W,
                         HEADER_H, SIDEBAR_W);
    /* status: last STATUS_H rows */
    win_status  = newwin(STATUS_H, cols, rows - STATUS_H, 0);
    keypad(win_content, TRUE);
    keypad(stdscr, TRUE);
}

static void destroy_windows(void) {
    if (win_header)  { delwin(win_header);  win_header  = NULL; }
    if (win_sidebar) { delwin(win_sidebar); win_sidebar = NULL; }
    if (win_content) { delwin(win_content); win_content = NULL; }
    if (win_status)  { delwin(win_status);  win_status  = NULL; }
}

/* ── Draw header ──────────────────────────────────────────────────────────── */
static void draw_header(void) {
    werase(win_header);
    wbkgd(win_header, COLOR_PAIR(CP_HEADER));
    wattron(win_header, COLOR_PAIR(CP_HEADER) | A_BOLD);
    int cols = getmaxx(win_header);
    mvwprintw(win_header, 0, 0, "%*s", cols, "");
    mvwprintw(win_header, 1, 0, "%*s", cols, "");
    mvwprintw(win_header, 2, 0, "%*s", cols, "");
    const char *title = "SERC Mini-OS";
    const char *sub   = "Smart Emergency Response Centre  |  CS 225  |  Copperbelt University";
    const char *keys  = "1-6:Navigate  ENTER:Select  Q:Quit";
    mvwprintw(win_header, 0, (cols - (int)strlen(title)) / 2, "%s", title);
    mvwprintw(win_header, 1, (cols - (int)strlen(sub))   / 2, "%s", sub);
    wattroff(win_header,  A_BOLD);
    mvwprintw(win_header, 2, (cols - (int)strlen(keys))  / 2, "%s", keys);
    wattroff(win_header, COLOR_PAIR(CP_HEADER));
    wrefresh(win_header);
}

/* ── Draw sidebar ─────────────────────────────────────────────────────────── */
static void draw_sidebar(void) {
    const char *items[] = {
        "  Dashboard",
        "1 Process Mgmt",
        "2 CPU Scheduling",
        "3 Memory",
        "4 IPC",
        "5 Deadlock",
        "6 Logs"
    };
    int n = 7;
    werase(win_sidebar);
    wbkgd(win_sidebar, COLOR_PAIR(CP_SIDEBAR));
    wattron(win_sidebar, COLOR_PAIR(CP_SIDEBAR));

    for (int i = 0; i < n; i++) {
        if (i == menu_cursor) {
            wattron(win_sidebar, COLOR_PAIR(CP_MENU_SEL) | A_BOLD);
            mvwprintw(win_sidebar, 2 + i * 2, 1, "%-*s", SIDEBAR_W - 2, items[i]);
            wattroff(win_sidebar, COLOR_PAIR(CP_MENU_SEL) | A_BOLD);
            wattron(win_sidebar, COLOR_PAIR(CP_SIDEBAR));
        } else {
            mvwprintw(win_sidebar, 2 + i * 2, 1, "%-*s", SIDEBAR_W - 2, items[i]);
        }
    }

    /* Process count indicator */
    int rows = getmaxy(win_sidebar);
    mvwprintw(win_sidebar, rows - 5, 1, "Processes: %d/%d", process_count, MAX_PROCESSES);
    mvwprintw(win_sidebar, rows - 4, 1, "Memory:    %dKB", total_memory > 0 ? total_memory - get_free_memory() : 0);
    mvwprintw(win_sidebar, rows - 3, 1, "Free:      %dKB", get_free_memory());

    wattroff(win_sidebar, COLOR_PAIR(CP_SIDEBAR));
    box(win_sidebar, 0, 0);
    wrefresh(win_sidebar);
}

/* ── Draw status bar ──────────────────────────────────────────────────────── */
static void draw_status(void) {
    werase(win_status);
    int cols = getmaxx(win_status);
    wbkgd(win_status, COLOR_PAIR(CP_STATUS));
    wattron(win_status, COLOR_PAIR(CP_STATUS));

    if (strlen(status_err) > 0) {
        wattron(win_status, COLOR_PAIR(CP_ERROR) | A_BOLD);
        mvwprintw(win_status, 0, 1, " ✗ %-*.*s", cols - 4, cols - 4, status_err);
        wattroff(win_status, COLOR_PAIR(CP_ERROR) | A_BOLD);
        wattron(win_status, COLOR_PAIR(CP_STATUS));
    } else {
        wattron(win_status, A_BOLD);
        mvwprintw(win_status, 0, 1, " ✓ %-*.*s", cols - 4, cols - 4, status_msg);
        wattroff(win_status, A_BOLD);
    }
    wattroff(win_status, COLOR_PAIR(CP_STATUS));
    wrefresh(win_status);
}

/* ── Input dialog popup ───────────────────────────────────────────────────── */
static void input_dialog(const char *prompt, char *buf, int buf_sz) {
    int rows = LINES, cols = COLS;
    int w = 50, h = 5;
    int y = (rows - h) / 2, x = (cols - w) / 2;
    WINDOW *dlg = newwin(h, w, y, x);
    wbkgd(dlg, COLOR_PAIR(CP_NORMAL));
    box(dlg, 0, 0);
    wattron(dlg, COLOR_PAIR(CP_ACCENT) | A_BOLD);
    mvwprintw(dlg, 1, 2, "%.*s", w - 4, prompt);
    wattroff(dlg, COLOR_PAIR(CP_ACCENT) | A_BOLD);
    mvwprintw(dlg, 3, 2, "> ");
    wrefresh(dlg);

    echo();
    curs_set(1);
    mvwgetnstr(dlg, 3, 4, buf, buf_sz - 1);
    noecho();
    curs_set(0);
    delwin(dlg);
    status_err[0] = '\0';
}

static int input_int_dialog(const char *prompt) {
    char buf[32] = "";
    input_dialog(prompt, buf, sizeof(buf));
    return atoi(buf);
}

/* ── Confirm dialog ───────────────────────────────────────────────────────── */
static int confirm_dialog(const char *msg) {
    int rows = LINES, cols = COLS;
    int w = 50, h = 5;
    int y = (rows - h) / 2, x = (cols - w) / 2;
    WINDOW *dlg = newwin(h, w, y, x);
    wbkgd(dlg, COLOR_PAIR(CP_NORMAL));
    box(dlg, 0, 0);
    wattron(dlg, A_BOLD);
    mvwprintw(dlg, 1, 2, "%.*s", w - 4, msg);
    wattroff(dlg, A_BOLD);
    mvwprintw(dlg, 3, 2, "[Y]es   [N]o");
    wrefresh(dlg);
    int c = wgetch(dlg);
    delwin(dlg);
    return (c == 'y' || c == 'Y');
}

/* ── Message popup ────────────────────────────────────────────────────────── */
static void msg_popup(const char *line1, const char *line2, int color_pair) {
    int rows = LINES, cols = COLS;
    int w = 56, h = 6;
    int y = (rows - h) / 2, x = (cols - w) / 2;
    WINDOW *pop = newwin(h, w, y, x);
    wbkgd(pop, COLOR_PAIR(CP_NORMAL));
    box(pop, 0, 0);
    wattron(pop, COLOR_PAIR(color_pair) | A_BOLD);
    mvwprintw(pop, 1, 2, "%.*s", w - 4, line1);
    wattroff(pop, A_BOLD);
    mvwprintw(pop, 2, 2, "%.*s", w - 4, line2);
    wattroff(pop, COLOR_PAIR(color_pair));
    mvwprintw(pop, 4, 2, "Press any key...");
    wrefresh(pop);
    wgetch(pop);
    delwin(pop);
}

/* ── Draw a button ────────────────────────────────────────────────────────── */
static void draw_button(WINDOW *w, int y, int x, const char *label, int selected) {
    wattron(w, COLOR_PAIR(selected ? CP_BUTTON_SEL : CP_BUTTON) | A_BOLD);
    mvwprintw(w, y, x, " %s ", label);
    wattroff(w, COLOR_PAIR(selected ? CP_BUTTON_SEL : CP_BUTTON) | A_BOLD);
}

/* ═══════════════════════════════════════════════════════════════════════════════
 * PART 6 — SCREEN RENDERERS
 * ═══════════════════════════════════════════════════════════════════════════════ */

/* ── DASHBOARD ────────────────────────────────────────────────────────────── */
static void draw_dashboard(void) {
    WINDOW *w = win_content;
    int rows = getmaxy(w), cols = getmaxx(w);
    werase(w);
    wbkgd(w, COLOR_PAIR(CP_NORMAL));
    box(w, 0, 0);

    wattron(w, COLOR_PAIR(CP_TITLE) | A_BOLD);
    mvwprintw(w, 1, (cols - 30) / 2, " SERC Mini-OS  —  System Dashboard ");
    wattroff(w, COLOR_PAIR(CP_TITLE) | A_BOLD);

    /* Process summary box */
    int box_y = 3, box_x = 2;
    wattron(w, COLOR_PAIR(CP_ACCENT) | A_BOLD);
    mvwprintw(w, box_y, box_x, "[ PROCESSES ]");
    wattroff(w, A_BOLD | COLOR_PAIR(CP_ACCENT));

    if (process_count == 0) {
        wattron(w, COLOR_PAIR(CP_WARNING));
        mvwprintw(w, box_y + 1, box_x, "No processes. Press 1 to load demo.");
        wattroff(w, COLOR_PAIR(CP_WARNING));
    } else {
        int cnt[5] = {0};
        for (int i = 0; i < process_count; i++) cnt[(int)process_table[i].state]++;
        wattron(w, COLOR_PAIR(CP_READY));
        mvwprintw(w, box_y + 1, box_x, "READY:%-3d", cnt[1]);
        wattroff(w, COLOR_PAIR(CP_READY));
        wattron(w, COLOR_PAIR(CP_RUNNING));
        mvwprintw(w, box_y + 1, box_x + 12, "RUNNING:%-3d", cnt[2]);
        wattroff(w, COLOR_PAIR(CP_RUNNING));
        wattron(w, COLOR_PAIR(CP_WAITING));
        mvwprintw(w, box_y + 1, box_x + 26, "WAITING:%-3d", cnt[3]);
        wattroff(w, COLOR_PAIR(CP_WAITING));
        wattron(w, COLOR_PAIR(CP_TERMINATED));
        mvwprintw(w, box_y + 1, box_x + 40, "DONE:%-3d", cnt[4]);
        wattroff(w, COLOR_PAIR(CP_TERMINATED));
        mvwprintw(w, box_y + 2, box_x, "Total: %d processes", process_count);

        /* Mini process table */
        int trow = box_y + 4;
        wattron(w, A_BOLD | A_UNDERLINE);
        mvwprintw(w, trow, box_x, "%-4s %-22s %-10s %-4s %-5s", "PID","Name","State","Pri","Burst");
        wattroff(w, A_BOLD | A_UNDERLINE);
        for (int i = 0; i < process_count && trow + 1 + i < rows - 4; i++) {
            PCB *p = &process_table[i];
            int cp = state_color(p->state);
            if (p->state == RUNNING) wattron(w, COLOR_PAIR(cp) | A_BOLD);
            else                     wattron(w, COLOR_PAIR(cp));
            mvwprintw(w, trow + 1 + i, box_x,
                      "%-4d %-22.*s %-10s %-4d %-5d",
                      p->pid, 22, p->name, state_str(p->state),
                      p->priority, p->burst_time);
            if (p->state == RUNNING) wattroff(w, COLOR_PAIR(cp) | A_BOLD);
            else                     wattroff(w, COLOR_PAIR(cp));
        }
    }

    /* Memory summary */
    if (total_memory > 0) {
        int my = rows - 8;
        wattron(w, COLOR_PAIR(CP_ACCENT) | A_BOLD);
        mvwprintw(w, my, box_x, "[ MEMORY ]");
        wattroff(w, A_BOLD | COLOR_PAIR(CP_ACCENT));
        int used = total_memory - get_free_memory();
        int bar_w = cols - 10;
        if (bar_w > 50) bar_w = 50;
        int used_bars = (bar_w * used) / total_memory;
        mvwprintw(w, my + 1, box_x, "[");
        for (int i = 0; i < bar_w; i++) {
            if (i < used_bars) {
                wattron(w, COLOR_PAIR(CP_MEM_USED));
                mvwprintw(w, my + 1, box_x + 1 + i, "#");
                wattroff(w, COLOR_PAIR(CP_MEM_USED));
            } else {
                wattron(w, COLOR_PAIR(CP_MEM_FREE));
                mvwprintw(w, my + 1, box_x + 1 + i, "-");
                wattroff(w, COLOR_PAIR(CP_MEM_FREE));
            }
        }
        mvwprintw(w, my + 1, box_x + 1 + bar_w, "] %d%%  Frag:%.0f%%",
                  (used * 100) / total_memory, get_fragmentation());
        mvwprintw(w, my + 2, box_x, "Used: %dKB  Free: %dKB  Total: %dKB",
                  used, get_free_memory(), total_memory);
    }

    /* Quick-start hint */
    wattron(w, COLOR_PAIR(CP_WARNING));
    mvwprintw(w, rows - 3, box_x, "Press 1 to manage processes, 2 for scheduling, 3 for memory...");
    wattroff(w, COLOR_PAIR(CP_WARNING));
    wrefresh(w);
}

/* ── PROCESS MANAGEMENT SCREEN ────────────────────────────────────────────── */
static void draw_process_screen(void) {
    WINDOW *w = win_content;
    int rows = getmaxy(w), cols = getmaxx(w);
    werase(w);
    wbkgd(w, COLOR_PAIR(CP_NORMAL));
    box(w, 0, 0);

    wattron(w, COLOR_PAIR(CP_TITLE) | A_BOLD);
    mvwprintw(w, 1, 2, "PROCESS MANAGEMENT");
    wattroff(w, COLOR_PAIR(CP_TITLE) | A_BOLD);

    /* Buttons */
    draw_button(w, 1, 22, "C:Create",  0);
    draw_button(w, 1, 32, "S:Suspend", 0);
    draw_button(w, 1, 43, "R:Resume",  0);
    draw_button(w, 1, 53, "T:Kill",    0);
    draw_button(w, 1, 61, "D:Demo",    0);

    /* Table header */
    wattron(w, A_BOLD | A_UNDERLINE);
    mvwprintw(w, 3, 2, "%-4s %-22s %-10s %-8s %-5s %-6s %-5s %-5s %-5s",
              "PID","Name","State","Priority","Burst","Remain","Wait","TAT","Mem");
    wattroff(w, A_BOLD | A_UNDERLINE);

    if (process_count == 0) {
        wattron(w, COLOR_PAIR(CP_WARNING));
        mvwprintw(w, 5, 2, "No processes. Press D to load demo processes.");
        wattroff(w, COLOR_PAIR(CP_WARNING));
    }

    for (int i = 0; i < process_count && 4 + i < rows - 4; i++) {
        PCB *p  = &process_table[i];
        int cp  = state_color(p->state);
        int row = 4 + i;
        if (p->state == RUNNING) wattron(w, COLOR_PAIR(cp) | A_BOLD);
        else                     wattron(w, COLOR_PAIR(cp));
        mvwprintw(w, row, 2,
                  "%-4d %-22.*s %-10s %-8s %-5d %-6d %-5d %-5d %-5d",
                  p->pid, 22, p->name, state_str(p->state), prio_str(p->priority),
                  p->burst_time, p->remaining_time, p->waiting_time,
                  p->turnaround_time, p->memory_required);
        if (p->state == RUNNING) wattroff(w, COLOR_PAIR(cp) | A_BOLD);
        else                     wattroff(w, COLOR_PAIR(cp));
    }

    /* State legend */
    int ly = rows - 4;
    mvwprintw(w, ly, 2, "Legend: ");
    wattron(w, COLOR_PAIR(CP_READY));    mvwprintw(w, ly, 10, "READY ");    wattroff(w, COLOR_PAIR(CP_READY));
    wattron(w, COLOR_PAIR(CP_RUNNING));  mvwprintw(w, ly, 17, "RUNNING ");  wattroff(w, COLOR_PAIR(CP_RUNNING));
    wattron(w, COLOR_PAIR(CP_WAITING));  mvwprintw(w, ly, 26, "WAITING ");  wattroff(w, COLOR_PAIR(CP_WAITING));
    wattron(w, COLOR_PAIR(CP_TERMINATED));mvwprintw(w, ly, 35, "TERMINATED"); wattroff(w, COLOR_PAIR(CP_TERMINATED));

    /* Stats */
    int cnt[5] = {0};
    for (int i = 0; i < process_count; i++) cnt[(int)process_table[i].state]++;
    mvwprintw(w, rows - 2, 2, "Total: %d  Ready: %d  Running: %d  Waiting: %d  Done: %d",
              process_count, cnt[1], cnt[2], cnt[3], cnt[4]);

    wrefresh(w);
}

static void handle_process_input(int ch) {
    switch (ch) {
    case 'c': case 'C': {
        char name[MAX_NAME_LEN] = "";
        input_dialog("Process name:", name, sizeof(name));
        if (strlen(name) == 0) break;
        int pri   = input_int_dialog("Priority (1=Critical, 5=Routine):");
        int burst = input_int_dialog("Burst time (ms):");
        int arr   = input_int_dialog("Arrival time:");
        int mem   = input_int_dialog("Memory required (KB):");
        create_process(name, pri, burst, arr, mem);
        break;
    }
    case 's': case 'S': {
        int pid = input_int_dialog("PID to suspend:");
        if (pid > 0) suspend_process(pid);
        break;
    }
    case 'r': case 'R': {
        int pid = input_int_dialog("PID to resume:");
        if (pid > 0) resume_process(pid);
        break;
    }
    case 't': case 'T': {
        int pid = input_int_dialog("PID to terminate:");
        if (pid > 0 && confirm_dialog("Terminate this process?"))
            terminate_process(pid);
        break;
    }
    case 'd': case 'D':
        if (confirm_dialog("Load 5 demo emergency processes?"))
            load_demo_processes();
        break;
    }
}

/* ── SCHEDULING SCREEN ────────────────────────────────────────────────────── */
static void draw_scheduling_screen(void) {
    WINDOW *w = win_content;
    int rows = getmaxy(w), cols = getmaxx(w);
    werase(w);
    wbkgd(w, COLOR_PAIR(CP_NORMAL));
    box(w, 0, 0);

    wattron(w, COLOR_PAIR(CP_TITLE) | A_BOLD);
    mvwprintw(w, 1, 2, "CPU SCHEDULING SIMULATION");
    wattroff(w, COLOR_PAIR(CP_TITLE) | A_BOLD);

    /* Algorithm buttons */
    const char *algos[] = {"F:FCFS","J:SJF","P:Priority","R:RoundRobin"};
    int bx = 2;
    for (int i = 0; i < 4; i++) {
        int sel = (sim.running || sim.finished) && sim.algorithm == i;
        draw_button(w, 1, bx, algos[i], sel);
        bx += strlen(algos[i]) + 3;
    }
    draw_button(w, 1, bx + 2, "SPACE:Step", 0);
    draw_button(w, 1, bx + 15, "A:Auto",  0);
    draw_button(w, 1, bx + 24, "X:Reset", 0);

    /* Process table header */
    wattron(w, A_BOLD | A_UNDERLINE);
    mvwprintw(w, 3, 2, "%-4s %-22s %-10s %-5s %-6s %-5s %-5s",
              "PID","Name","State","Burst","Remain","Wait","TAT");
    wattroff(w, A_BOLD | A_UNDERLINE);

    int table_rows = (rows - 16 < 10) ? 10 : rows - 16;
    for (int i = 0; i < process_count && i < table_rows; i++) {
        PCB *p  = &process_table[i];
        int cp  = state_color(p->state);
        int row = 4 + i;
        if (p->state == RUNNING) wattron(w, COLOR_PAIR(cp) | A_BOLD | A_REVERSE);
        else                     wattron(w, COLOR_PAIR(cp));
        mvwprintw(w, row, 2, "%-4d %-22.*s %-10s %-5d %-6d %-5d %-5d",
                  p->pid, 22, p->name, state_str(p->state),
                  p->burst_time, p->remaining_time,
                  p->waiting_time, p->turnaround_time);
        if (p->state == RUNNING) wattroff(w, COLOR_PAIR(cp) | A_BOLD | A_REVERSE);
        else                     wattroff(w, COLOR_PAIR(cp));
    }

    /* CPU clock */
    int gantt_y = rows - 9;
    wattron(w, COLOR_PAIR(CP_ACCENT) | A_BOLD);
    mvwprintw(w, gantt_y - 1, 2, "[ CPU Clock: T=%-4d ]  Completed: %d/%d",
              sim.current_time, sim.completed, process_count);
    wattroff(w, COLOR_PAIR(CP_ACCENT) | A_BOLD);

    /* Gantt bar */
    mvwprintw(w, gantt_y, 2, "Gantt: ");
    int gx = 9;
    int max_gx = cols - 4;
    for (int i = 0; i < sim.gantt_len && gx < max_gx - 4; i++) {
        int dur = sim.gantt_time[i+1] - sim.gantt_time[i];
        if (dur <= 0) dur = 1;
        int disp = (dur > max_gx - gx - 4) ? max_gx - gx - 4 : dur;
        int cp = (sim.gantt_pid[i] == 0) ? CP_NORMAL :
                 CP_READY + ((sim.gantt_pid[i] - 1) % 4);
        wattron(w, COLOR_PAIR(cp) | A_BOLD);
        for (int d = 0; d < disp && gx < max_gx - 2; d++, gx++)
            mvwaddch(w, gantt_y, gx, (d == 0) ? '|' : 
                     (sim.gantt_pid[i] == 0 ? '-' : 'X'));
        wattroff(w, COLOR_PAIR(cp) | A_BOLD);
    }
    if (gx < max_gx) mvwaddch(w, gantt_y, gx, '|');

    /* Progress bar */
    if (process_count > 0) {
        int total_burst = 0;
        for (int i = 0; i < process_count; i++) total_burst += process_table[i].burst_time;
        int done_burst = total_burst;
        for (int i = 0; i < process_count; i++) done_burst -= process_table[i].remaining_time;
        int bar_w = cols - 16;
        if (bar_w > 60) bar_w = 60;
        int filled = (bar_w * done_burst) / (total_burst > 0 ? total_burst : 1);
        mvwprintw(w, gantt_y + 1, 2, "Progress [");
        for (int i = 0; i < bar_w; i++) {
            if (i < filled) {
                wattron(w, COLOR_PAIR(CP_SUCCESS) | A_BOLD);
                mvwaddch(w, gantt_y + 1, 12 + i, '=');
                wattroff(w, COLOR_PAIR(CP_SUCCESS) | A_BOLD);
            } else {
                mvwaddch(w, gantt_y + 1, 12 + i, ' ');
            }
        }
        mvwprintw(w, gantt_y + 1, 12 + bar_w, "] %d%%",
                  total_burst > 0 ? (done_burst * 100) / total_burst : 0);
    }

    /* Metrics */
    if (sim.finished) {
        int my = gantt_y + 3;
        wattron(w, COLOR_PAIR(CP_SUCCESS) | A_BOLD);
        mvwprintw(w, my, 2,
                  "COMPLETE ► Avg Wait: %.2fms  Avg TAT: %.2fms  CPU: %.1f%%",
                  sim.metrics.avg_waiting_time,
                  sim.metrics.avg_turnaround_time,
                  sim.metrics.cpu_utilization);
        wattroff(w, COLOR_PAIR(CP_SUCCESS) | A_BOLD);
    }

    if (process_count == 0) {
        wattron(w, COLOR_PAIR(CP_WARNING));
        mvwprintw(w, rows - 3, 2, "No processes! Go to screen 1 and press D to load demo.");
        wattroff(w, COLOR_PAIR(CP_WARNING));
    } else if (!sim.running && !sim.finished) {
        wattron(w, COLOR_PAIR(CP_WARNING));
        mvwprintw(w, rows - 3, 2, "Press F/J/P/R to choose algorithm, then SPACE to step or A for auto.");
        wattroff(w, COLOR_PAIR(CP_WARNING));
    }

    wrefresh(w);
}

static void handle_scheduling_input(int ch) {
    if (process_count == 0) {
        set_error("No processes! Go to screen 1 and load demo first.");
        return;
    }
    switch (ch) {
    case 'f': case 'F': sim_init(0, 1); set_status("FCFS simulation ready. Press SPACE to step."); break;
    case 'j': case 'J': sim_init(1, 1); set_status("SJF simulation ready. Press SPACE to step."); break;
    case 'p': case 'P': sim_init(2, 1); set_status("Priority simulation ready. Press SPACE to step."); break;
    case 'r': case 'R': {
        int q = input_int_dialog("Round Robin quantum (ms):");
        if (q <= 0) q = 5;
        sim_init(3, q);
        set_status("Round Robin (q=%d) ready. Press SPACE to step.", q);
        break;
    }
    case ' ':
        if (!sim.running && !sim.finished)
            { set_error("Choose algorithm first (F/J/P/R)"); break; }
        if (!sim_step() && !sim.finished) {
            sim.finished = 1;
            set_status("Simulation complete!");
        } else {
            set_status("T=%d | Running: %s | Completed: %d/%d",
                       sim.current_time,
                       sim.running_idx >= 0 ? process_table[sim.running_idx].name : "IDLE",
                       sim.completed, process_count);
        }
        break;
    case 'a': case 'A':
        /* Auto-run with animation */
        if (!sim.running && !sim.finished)
            { set_error("Choose algorithm first (F/J/P/R)"); break; }
        set_status("Auto-running simulation...");
        draw_scheduling_screen();
        draw_status();
        while (!sim.finished) {
            sim_step();
            draw_scheduling_screen();
            draw_status();
            wrefresh(win_content);
            napms(120);
            /* Allow abort with any key */
            wtimeout(win_content, 0);
            int k = wgetch(win_content);
            wtimeout(win_content, -1);
            if (k == 'q' || k == 'Q' || k == 27) break;
        }
        if (sim.finished) set_status("Simulation complete! AvgWT=%.1fms AvgTAT=%.1fms",
                                     sim.metrics.avg_waiting_time, sim.metrics.avg_turnaround_time);
        break;
    case 'x': case 'X':
        reset_process_metrics();
        memset(&sim, 0, sizeof(sim));
        sim.running_idx = -1;
        set_status("Simulation reset. All processes restored to READY.");
        break;
    }
}

/* ── MEMORY SCREEN ────────────────────────────────────────────────────────── */
static void draw_memory_screen(void) {
    WINDOW *w = win_content;
    int rows = getmaxy(w), cols = getmaxx(w);
    werase(w);
    wbkgd(w, COLOR_PAIR(CP_NORMAL));
    box(w, 0, 0);

    wattron(w, COLOR_PAIR(CP_TITLE) | A_BOLD);
    mvwprintw(w, 1, 2, "MEMORY MANAGEMENT");
    wattroff(w, COLOR_PAIR(CP_TITLE) | A_BOLD);

    draw_button(w, 1, 22, "F:FirstFit", 0);
    draw_button(w, 1, 35, "B:BestFit",  0);
    draw_button(w, 1, 47, "W:WorstFit", 0);
    draw_button(w, 1, 60, "D:Free",     0);
    draw_button(w, 1, 69, "L:Demo",     0);

    if (total_memory == 0) {
        wattron(w, COLOR_PAIR(CP_WARNING));
        mvwprintw(w, 3, 2, "Memory not initialised. Press L to load demo (256KB).");
        wattroff(w, COLOR_PAIR(CP_WARNING));
        wrefresh(w); return;
    }

    /* Visual memory bar */
    int used = total_memory - get_free_memory();
    int bar_w = cols - 8;
    if (bar_w > 70) bar_w = 70;
    mvwprintw(w, 3, 2, "Memory map  (%dKB total):", total_memory);
    mvwaddch(w, 4, 2, '[');

    /* Draw each block as a proportional segment */
    int px = 3;
    for (int i = 0; i < num_blocks; i++) {
        int seg = (bar_w * mem_blocks[i].size) / total_memory;
        if (seg < 1) seg = 1;
        int cp = (mem_blocks[i].status == FREE_BLOCK) ? CP_MEM_FREE : CP_MEM_USED;
        wattron(w, COLOR_PAIR(cp));
        for (int j = 0; j < seg && px < bar_w + 3; j++, px++) {
            mvwaddch(w, 4, px,
                     mem_blocks[i].status == FREE_BLOCK ? '-' :
                     (mem_blocks[i].proc_name[0] ? mem_blocks[i].proc_name[0] : '#'));
        }
        wattroff(w, COLOR_PAIR(cp));
    }
    mvwaddch(w, 4, bar_w + 3, ']');
    mvwprintw(w, 4, bar_w + 5, " %d%%",
              total_memory > 0 ? (used * 100) / total_memory : 0);

    mvwprintw(w, 5, 2, "Used: %dKB  Free: %dKB  Fragmentation: %.1f%%",
              used, get_free_memory(), get_fragmentation());

    /* Block table */
    wattron(w, A_BOLD | A_UNDERLINE);
    mvwprintw(w, 7, 2, "%-4s %-8s %-6s %-12s %-24s",
              "Blk","Address","KB","Status","Owner");
    wattroff(w, A_BOLD | A_UNDERLINE);

    for (int i = 0; i < num_blocks && 8 + i < rows - 4; i++) {
        MemoryBlock *b = &mem_blocks[i];
        int cp = (b->status == FREE_BLOCK) ? CP_MEM_FREE : CP_MEM_USED;
        wattron(w, COLOR_PAIR(cp));
        mvwprintw(w, 8 + i, 2,
                  "%-4d %-8d %-6d %-12s %-24.*s",
                  b->block_id, b->start_address, b->size,
                  b->status == FREE_BLOCK ? "FREE" : "ALLOCATED",
                  24, b->status == ALLOCATED_BLOCK ? b->proc_name : "—");
        wattroff(w, COLOR_PAIR(cp));
    }

    wrefresh(w);
}

static void handle_memory_input(int ch) {
    switch (ch) {
    case 'l': case 'L': {
        init_memory_manager(256);
        first_fit_allocate(1, "Ambulance Dispatch",    40);
        best_fit_allocate (2, "Fire Alert Processing", 30);
        worst_fit_allocate(3, "Police Coordination",   70);
        best_fit_allocate (4, "Status Reporter",       20);
        set_status("Demo scenario loaded: 4 allocations in 256KB memory.");
        break;
    }
    case 'f': case 'F': {
        if (total_memory == 0) init_memory_manager(256);
        int pid  = input_int_dialog("PID:");
        char nm[MAX_NAME_LEN] = ""; input_dialog("Name:", nm, sizeof(nm));
        int  kb  = input_int_dialog("Size (KB):");
        first_fit_allocate(pid, nm, kb);
        break;
    }
    case 'b': case 'B': {
        if (total_memory == 0) init_memory_manager(256);
        int pid  = input_int_dialog("PID:");
        char nm[MAX_NAME_LEN] = ""; input_dialog("Name:", nm, sizeof(nm));
        int  kb  = input_int_dialog("Size (KB):");
        best_fit_allocate(pid, nm, kb);
        break;
    }
    case 'w': case 'W': {
        if (total_memory == 0) init_memory_manager(256);
        int pid  = input_int_dialog("PID:");
        char nm[MAX_NAME_LEN] = ""; input_dialog("Name:", nm, sizeof(nm));
        int  kb  = input_int_dialog("Size (KB):");
        worst_fit_allocate(pid, nm, kb);
        break;
    }
    case 'd': case 'D': {
        int pid = input_int_dialog("PID to free:");
        if (pid > 0) deallocate_memory(pid);
        break;
    }
    }
}

/* ── IPC SCREEN ───────────────────────────────────────────────────────────── */
static void draw_ipc_screen(void) {
    WINDOW *w = win_content;
    int rows = getmaxy(w), cols = getmaxx(w);
    werase(w);
    wbkgd(w, COLOR_PAIR(CP_NORMAL));
    box(w, 0, 0);
    wattron(w, COLOR_PAIR(CP_TITLE) | A_BOLD);
    mvwprintw(w, 1, 2, "INTER-PROCESS COMMUNICATION (IPC)");
    wattroff(w, COLOR_PAIR(CP_TITLE) | A_BOLD);

    int y = 3;
    wattron(w, COLOR_PAIR(CP_ACCENT) | A_BOLD);
    mvwprintw(w, y++, 2, "Three POSIX IPC mechanisms are demonstrated:");
    wattroff(w, COLOR_PAIR(CP_ACCENT) | A_BOLD); y++;

    mvwprintw(w, y++, 4, "1. PIPES         — Unidirectional byte-stream between processes");
    mvwprintw(w, y++, 4, "                   Child (Field Unit) sends IncidentReport structs");
    mvwprintw(w, y++, 4, "                   Parent (Dispatcher) reads and processes them"); y++;
    mvwprintw(w, y++, 4, "2. MESSAGE QUEUE — Priority-ordered discrete messages (mq_open)");
    mvwprintw(w, y++, 4, "                   Higher urgency messages delivered first"); y++;
    mvwprintw(w, y++, 4, "3. SHARED MEMORY — Fastest IPC; both processes share same memory");
    mvwprintw(w, y++, 4, "                   Protected by spinlock for mutual exclusion"); y++;

    wattron(w, COLOR_PAIR(CP_WARNING) | A_BOLD);
    mvwprintw(w, y++, 2, "NOTE: Demos run in terminal (ncurses paused during execution).");
    wattroff(w, COLOR_PAIR(CP_WARNING) | A_BOLD); y++;

    draw_button(w, y, 2, "1:Run Pipes Demo",        0);
    draw_button(w, y, 22,"2:Run Message Queue Demo", 0);
    draw_button(w, y, 50,"3:Run Shared Memory Demo", 0);
    y += 2;
    draw_button(w, y, 2, "A:Run All Three Demos",    0);

    /* Show recent IPC log entries */
    y += 2;
    wattron(w, COLOR_PAIR(CP_ACCENT));
    mvwprintw(w, y++, 2, "Recent IPC log:");
    wattroff(w, COLOR_PAIR(CP_ACCENT));
    int shown = 0;
    for (int i = log_count - 1; i >= 0 && shown < 4 && y + shown < rows - 2; i--) {
        if (strstr(log_buffer[i], "IPC") || strstr(log_buffer[i], "Pipe") ||
            strstr(log_buffer[i], "Queue") || strstr(log_buffer[i], "Shared")) {
            mvwprintw(w, y + shown, 4, "%-*.*s", cols - 6, cols - 6, log_buffer[i]);
            shown++;
        }
    }
    (void)cols;
    wrefresh(w);
}

/* Run IPC demos by temporarily exiting ncurses */
typedef struct {
    int  task_id; int priority;
    char description[128]; char unit_type[20];
} IncidentReport;
typedef struct { int msg_id; int urgency; char payload[200]; } SERCMessage;
typedef struct {
    int count; int lock;
    struct { int id; int status; char description[100]; } records[10];
} SharedDashboard;

static void run_pipe_demo(void) {
    def_prog_mode(); endwin();
    printf("\n============================\n  IPC Demo: PIPES\n============================\n");
    int fd[2];
    if (pipe(fd) == -1) { printf("[IPC] pipe() failed\n"); reset_prog_mode(); refresh(); return; }
    pid_t pid = fork();
    if (pid == 0) {
        close(fd[0]);
        IncidentReport rpts[] = {
            {101,1,"Cardiac arrest — Main Street","AMBULANCE"},
            {102,2,"Building fire — Industrial Zone","FIRE"},
            {103,3,"Armed robbery — City Bank","POLICE"},
        };
        for (int i = 0; i < 3; i++) {
            write(fd[1], &rpts[i], sizeof(IncidentReport));
            printf("[FIELD UNIT]  Sent: Task #%d | %s\n", rpts[i].task_id, rpts[i].unit_type);
            usleep(100000);
        }
        close(fd[1]); _exit(0);
    } else {
        close(fd[1]);
        IncidentReport recv;
        printf("[DISPATCHER]  Waiting for reports...\n");
        while (read(fd[0], &recv, sizeof(IncidentReport)) > 0)
            printf("[DISPATCHER]  Task #%d | P%d | %s | '%s'\n",
                   recv.task_id, recv.priority, recv.unit_type, recv.description);
        close(fd[0]); wait(NULL);
    }
    printf("\nPress ENTER to return...\n"); getchar();
    push_log("IPC: Pipes demo completed");
    reset_prog_mode(); refresh();
}

static void run_mq_demo(void) {
    def_prog_mode(); endwin();
    printf("\n============================\n  IPC Demo: MESSAGE QUEUE\n============================\n");
    mq_unlink("/serc_mq2");
    struct mq_attr attr = {.mq_flags=0,.mq_maxmsg=10,.mq_msgsize=256};
    mqd_t mq = mq_open("/serc_mq2", O_CREAT|O_RDWR, 0644, &attr);
    if (mq == (mqd_t)-1) {
        printf("[IPC] mq_open failed: %s\n", strerror(errno));
        printf("Press ENTER to return...\n"); getchar();
        push_log("IPC: MQ demo skipped (kernel support required)");
        reset_prog_mode(); refresh(); return;
    }
    pid_t pid = fork();
    if (pid == 0) {
        SERCMessage msgs[] = {
            {201,5,"POLICE: Routine patrol"},
            {202,1,"AMBULANCE: CRITICAL — accident"},
            {203,3,"FIRE: Smoke detected"},
            {204,2,"POLICE: Hostage situation"},
        };
        for (int i = 0; i < 4; i++) {
            char buf[256]; memcpy(buf, &msgs[i], sizeof(SERCMessage));
            mq_send(mq, buf, sizeof(SERCMessage), (unsigned)(6 - msgs[i].urgency));
            printf("[UNIT]  Enqueued Msg #%d urgency=%d\n", msgs[i].msg_id, msgs[i].urgency);
        }
        mq_close(mq); _exit(0);
    } else {
        wait(NULL);
        printf("[DISPATCHER]  Processing (highest urgency first):\n");
        char buf[256]; unsigned pri;
        for (int i = 0; i < 4; i++) {
            if (mq_receive(mq, buf, 256, &pri) > 0) {
                SERCMessage *m = (SERCMessage *)buf;
                printf("[DISPATCHER]  Msg #%d urgency=%d — %s\n", m->msg_id, m->urgency, m->payload);
            }
        }
        mq_close(mq); mq_unlink("/serc_mq2");
    }
    printf("\nPress ENTER to return...\n"); getchar();
    push_log("IPC: Message Queue demo completed");
    reset_prog_mode(); refresh();
}

static void run_shm_demo(void) {
    def_prog_mode(); endwin();
    printf("\n============================\n  IPC Demo: SHARED MEMORY\n============================\n");
    shm_unlink("/serc_shm2");
    int shm_fd = shm_open("/serc_shm2", O_CREAT|O_RDWR, 0644);
    if (shm_fd == -1) { printf("[IPC] shm_open failed\n"); reset_prog_mode(); refresh(); return; }
    ftruncate(shm_fd, sizeof(SharedDashboard));
    SharedDashboard *db = (SharedDashboard *)
        mmap(NULL, sizeof(SharedDashboard), PROT_READ|PROT_WRITE, MAP_SHARED, shm_fd, 0);
    if (db == MAP_FAILED) { close(shm_fd); reset_prog_mode(); refresh(); return; }
    memset(db, 0, sizeof(SharedDashboard));
    pid_t pid = fork();
    if (pid == 0) {
        while (db->lock) ;
        db->lock = 1;
        const char *inc[] = {"Flood alert — Riverside","Power outage — Hospital","Gas leak — Zone B"};
        for (int i = 0; i < 3; i++) {
            int idx = db->count++;
            db->records[idx].id = 300 + i; db->records[idx].status = 0;
            strncpy(db->records[idx].description, inc[i], 99);
            printf("[FIELD UNIT]  Wrote: Incident #%d — %s\n", db->records[idx].id, inc[i]);
        }
        db->lock = 0; _exit(0);
    } else {
        wait(NULL);
        printf("[DISPATCHER]  Reading shared dashboard:\n");
        for (int i = 0; i < db->count; i++) {
            db->records[i].status = 1;
            printf("[DISPATCHER]  Incident #%d dispatched: %s\n",
                   db->records[i].id, db->records[i].description);
        }
        munmap(db, sizeof(SharedDashboard)); close(shm_fd); shm_unlink("/serc_shm2");
    }
    printf("\nPress ENTER to return...\n"); getchar();
    push_log("IPC: Shared Memory demo completed");
    reset_prog_mode(); refresh();
}

static void handle_ipc_input(int ch) {
    switch (ch) {
    case '1': run_pipe_demo();  break;
    case '2': run_mq_demo();    break;
    case '3': run_shm_demo();   break;
    case 'a': case 'A':
        run_pipe_demo();
        run_mq_demo();
        run_shm_demo();
        break;
    }
    set_status("IPC demo complete. Check logs for entries.");
}

/* ── DEADLOCK SCREEN ──────────────────────────────────────────────────────── */
static void draw_deadlock_screen(void) {
    WINDOW *w = win_content;
    int rows = getmaxy(w), cols = getmaxx(w);
    werase(w);
    wbkgd(w, COLOR_PAIR(CP_NORMAL));
    box(w, 0, 0);
    wattron(w, COLOR_PAIR(CP_TITLE) | A_BOLD);
    mvwprintw(w, 1, 2, "DEADLOCK HANDLING — BANKER'S ALGORITHM");
    wattroff(w, COLOR_PAIR(CP_TITLE) | A_BOLD);

    draw_button(w, 1, 42, "I:Init", 0);
    draw_button(w, 1, 51, "Q:Request", 0);
    draw_button(w, 1, 63, "L:Release", 0);
    draw_button(w, 1, 75, "D:Demo", 0);

    if (banker.n_proc == 0) {
        wattron(w, COLOR_PAIR(CP_WARNING));
        mvwprintw(w, 3, 2, "Banker's state not initialised. Press I to init or D for demo.");
        wattroff(w, COLOR_PAIR(CP_WARNING));
        wrefresh(w); return;
    }

    static const char *res_names[MAX_RES] = {"CommCh","Ambul","FireTr","Police"};
    int y = 3;

    /* Available */
    wattron(w, COLOR_PAIR(CP_ACCENT) | A_BOLD);
    mvwprintw(w, y++, 2, "Available Resources:");
    wattroff(w, A_BOLD | COLOR_PAIR(CP_ACCENT));
    for (int r = 0; r < banker.n_res; r++)
        mvwprintw(w, y, 4 + r * 14, "%s=%-3d", res_names[r], banker.available[r]);
    y += 2;

    /* Table header */
    wattron(w, A_BOLD | A_UNDERLINE);
    mvwprintw(w, y++, 2, "%-20s", "Process");
    for (int r = 0; r < banker.n_res; r++)
        mvwprintw(w, y - 1, 22 + r * 7, "A-%-4s", res_names[r]);
    for (int r = 0; r < banker.n_res; r++)
        mvwprintw(w, y - 1, 22 + banker.n_res * 7 + r * 7, "N-%-4s", res_names[r]);
    wattroff(w, A_BOLD | A_UNDERLINE);

    for (int i = 0; i < banker.n_proc && y + i < rows - 8; i++) {
        mvwprintw(w, y + i, 2, "%-20.20s", banker.proc_names[i]);
        for (int r = 0; r < banker.n_res; r++)
            mvwprintw(w, y + i, 22 + r * 7, "%-7d", banker.allocated[i][r]);
        for (int r = 0; r < banker.n_res; r++)
            mvwprintw(w, y + i, 22 + banker.n_res * 7 + r * 7, "%-7d", banker.need[i][r]);
    }
    y += banker.n_proc + 1;

    /* Safety check */
    int seq[MAX_PROC]; int len;
    if (is_safe_state(seq, &len)) {
        wattron(w, COLOR_PAIR(CP_SUCCESS) | A_BOLD);
        mvwprintw(w, y++, 2, "System State: SAFE ✓");
        wattroff(w, A_BOLD);
        mvwprintw(w, y, 2, "Safe sequence: ");
        int sx = 17;
        for (int k = 0; k < len && sx < cols - 4; k++) {
            mvwprintw(w, y, sx, "<%s>", banker.proc_names[seq[k]]);
            sx += (int)strlen(banker.proc_names[seq[k]]) + 2;
            if (k < len - 1) { mvwprintw(w, y, sx, " → "); sx += 4; }
        }
        wattroff(w, COLOR_PAIR(CP_SUCCESS));
    } else {
        wattron(w, COLOR_PAIR(CP_ERROR) | A_BOLD);
        mvwprintw(w, y++, 2, "System State: UNSAFE ✗ — Deadlock possible!");
        wattroff(w, COLOR_PAIR(CP_ERROR) | A_BOLD);
    }

    wrefresh(w);
}

static void handle_deadlock_input(int ch) {
    switch (ch) {
    case 'i': case 'I':
    case 'd': case 'D':
        init_default_banker();
        set_status("Banker's state initialised with 5 SERC processes.");
        break;
    case 'q': case 'Q': {
        if (banker.n_proc == 0) { set_error("Init banker first (I or D)."); break; }
        int pi = input_int_dialog("Process index (0-4):") ;
        if (pi < 0 || pi >= banker.n_proc) { set_error("Invalid index"); break; }
        char msg_buf[128];
        snprintf(msg_buf, sizeof(msg_buf),
                 "Requesting for '%s' — enter resources:", banker.proc_names[pi]);
        int req[MAX_RES] = {0};
        for (int r = 0; r < banker.n_res; r++) {
            char prompt[64];
            snprintf(prompt, sizeof(prompt), "CommCh/Ambul/FireTr/Police [%d]:", r);
            req[r] = input_int_dialog(prompt);
        }
        char result[128];
        int granted = request_resources(pi, req, result, sizeof(result));
        if (granted) {
            msg_popup("Resource Request", result, CP_SUCCESS);
            set_status("%s", result);
        } else {
            msg_popup("Resource Request", result, CP_ERROR);
            set_error("%s", result);
        }
        break;
    }
    case 'l': case 'L': {
        if (banker.n_proc == 0) { set_error("Init banker first."); break; }
        int pi = input_int_dialog("Process index (0-4):");
        if (pi < 0 || pi >= banker.n_proc) { set_error("Invalid index"); break; }
        int rel[MAX_RES] = {0};
        for (int r = 0; r < banker.n_res; r++) {
            char prompt[64];
            snprintf(prompt, sizeof(prompt), "Release resource [%d]:", r);
            rel[r] = input_int_dialog(prompt);
        }
        release_resources(pi, rel);
        break;
    }
    }
}

/* ── LOGS SCREEN ──────────────────────────────────────────────────────────── */
static void draw_logs_screen(void) {
    WINDOW *w = win_content;
    int rows = getmaxy(w), cols = getmaxx(w);
    werase(w);
    wbkgd(w, COLOR_PAIR(CP_NORMAL));
    box(w, 0, 0);
    wattron(w, COLOR_PAIR(CP_TITLE) | A_BOLD);
    mvwprintw(w, 1, 2, "SYSTEM LOGS");
    wattroff(w, COLOR_PAIR(CP_TITLE) | A_BOLD);

    draw_button(w, 1, 16, "↑/↓:Scroll", 0);
    draw_button(w, 1, 29, "C:Clear",    0);

    int visible = rows - 5;
    int start   = log_scroll - visible;
    if (start < 0) start = 0;

    wattron(w, A_BOLD | A_UNDERLINE);
    mvwprintw(w, 2, 2, "%-*s", cols - 4, "Time       Event");
    wattroff(w, A_BOLD | A_UNDERLINE);

    for (int i = 0; i < visible && start + i < log_count; i++) {
        int li = start + i;
        /* Colour-code by content */
        int cp = CP_NORMAL;
        if (strstr(log_buffer[li], "ERROR") || strstr(log_buffer[li], "DENIED"))
            cp = CP_ERROR;
        else if (strstr(log_buffer[li], "GRANTED") || strstr(log_buffer[li], "complete"))
            cp = CP_SUCCESS;
        else if (strstr(log_buffer[li], "Simulation") || strstr(log_buffer[li], "alloc"))
            cp = CP_ACCENT;
        else if (strstr(log_buffer[li], "Suspended") || strstr(log_buffer[li], "WAITING"))
            cp = CP_WARNING;

        wattron(w, COLOR_PAIR(cp));
        mvwprintw(w, 3 + i, 2, "%-*.*s", cols - 4, cols - 4, log_buffer[li]);
        wattroff(w, COLOR_PAIR(cp));
    }

    mvwprintw(w, rows - 2, 2, "Lines: %d/%d  (scroll: %d)",
              log_count, LOG_BUF_LINES, log_scroll);
    wrefresh(w);
}

static void handle_logs_input(int ch) {
    switch (ch) {
    case KEY_UP:    if (log_scroll > 0) log_scroll--;           break;
    case KEY_DOWN:  if (log_scroll < log_count) log_scroll++;   break;
    case 'c': case 'C':
        if (confirm_dialog("Clear all log entries?")) {
            log_count  = 0;
            log_scroll = 0;
            status_msg[0] = '\0';
            set_status("Logs cleared.");
        }
        break;
    }
}

/* ── Render current screen ────────────────────────────────────────────────── */
static void render_screen(void) {
    switch (current_screen) {
    case SCR_DASHBOARD:  draw_dashboard();         break;
    case SCR_PROCESSES:  draw_process_screen();    break;
    case SCR_SCHEDULING: draw_scheduling_screen(); break;
    case SCR_MEMORY:     draw_memory_screen();     break;
    case SCR_IPC:        draw_ipc_screen();        break;
    case SCR_DEADLOCK:   draw_deadlock_screen();   break;
    case SCR_LOGS:       draw_logs_screen();       break;
    }
}

static void handle_input(int ch) {
    /* Global navigation */
    if (ch == '0') { current_screen = SCR_DASHBOARD; menu_cursor = 0; return; }
    if (ch >= '1' && ch <= '6') {
        current_screen = ch - '0';
        menu_cursor    = current_screen;
        status_err[0]  = '\0';
        return;
    }
    if (ch == KEY_UP) {
        if (menu_cursor > 0) { menu_cursor--; current_screen = menu_cursor; }
        return;
    }
    if (ch == KEY_DOWN) {
        if (menu_cursor < 6) { menu_cursor++; current_screen = menu_cursor; }
        return;
    }

    /* Screen-specific input */
    switch (current_screen) {
    case SCR_PROCESSES:  handle_process_input(ch);    break;
    case SCR_SCHEDULING: handle_scheduling_input(ch); break;
    case SCR_MEMORY:     handle_memory_input(ch);     break;
    case SCR_IPC:        handle_ipc_input(ch);        break;
    case SCR_DEADLOCK:   handle_deadlock_input(ch);   break;
    case SCR_LOGS:       handle_logs_input(ch);       break;
    }
}

/* ═══════════════════════════════════════════════════════════════════════════════
 * PART 7 — MAIN
 * ═══════════════════════════════════════════════════════════════════════════════ */

int main(void) {
    /* Initialise OS subsystems */
    init_process_manager();
    init_file_manager();
    memset(&sim, 0, sizeof(sim));
    sim.running_idx = -1;

    /* Initialise ncurses */
    initscr();
    noecho();
    cbreak();
    curs_set(0);
    keypad(stdscr, TRUE);

    if (!has_colors()) {
        endwin();
        fprintf(stderr, "Error: terminal does not support colours.\n");
        return 1;
    }

    if (LINES < MIN_LINES || COLS < MIN_COLS) {
        endwin();
        fprintf(stderr, "Error: terminal too small. Need %dx%d, got %dx%d.\n",
                MIN_COLS, MIN_LINES, COLS, LINES);
        return 1;
    }

    init_colors();
    create_windows();

    push_log("SERC Mini-OS started");
    push_log("Press 1-6 to navigate, Q to quit");
    set_status("Welcome! Press 1 → D to load demo processes, then 2 to simulate.");

    /* Main event loop */
    int running = 1;
    while (running) {
        /* Draw all panels */
        draw_header();
        draw_sidebar();
        render_screen();
        draw_status();

        /* Get input */
        int ch = wgetch(win_content);

        if (ch == 'q' || ch == 'Q' || ch == 27) {
            if (confirm_dialog("Quit SERC Mini-OS?")) running = 0;
        } else if (ch == KEY_RESIZE) {
            destroy_windows();
            clear();
            if (LINES >= MIN_LINES && COLS >= MIN_COLS) {
                create_windows();
            } else {
                endwin();
                fprintf(stderr, "Terminal too small after resize (%dx%d).\n", COLS, LINES);
                return 1;
            }
        } else {
            handle_input(ch);
        }
    }

    push_log("SERC Mini-OS shutdown");
    destroy_windows();
    endwin();
    printf("\nSERC Mini-OS — Goodbye.\n");
    return 0;
}
