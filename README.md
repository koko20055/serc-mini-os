# SERC Mini-OS — Terminal UI (ncurses)

## Setup (one time only)

Open your WSL terminal and run:
```bash
sudo apt install libncurses5-dev -y
```

## Compile
```bash
gcc serc_os_ui.c -o serc_os_ui -lrt -lpthread -lm -lncurses -std=c99
```

## Run
```bash
./serc_os_ui
```

## Navigation
| Key | Action |
|-----|--------|
| `1` | Process Management |
| `2` | CPU Scheduling Simulation |
| `3` | Memory Management |
| `4` | IPC Demonstrations |
| `5` | Deadlock (Banker's Algorithm) |
| `6` | System Logs |
| `Q` | Quit |

## Quick Demo
1. Press `1` → press `D` → 5 demo processes load
2. Press `2` → press `F` → press `A` → watch live scheduling animation
3. Press `3` → press `L` → see memory blocks and fragmentation
4. Press `5` → press `D` → `Q` → see safe/unsafe resource requests
