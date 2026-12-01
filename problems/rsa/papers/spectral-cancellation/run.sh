#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
gcc -O3 -Wall -Wextra -Werror -std=c11 interval.c -lgmp -o interval
gcc -O3 -Wall -Wextra -Werror -std=c11 torus.c -lgmp -o torus
python3 verify.py
python3 shifted.py
python3 large.py
python3 reuse.py
python3 conic.py
python3 verify_torus.py
