"""Run a script with a wall-clock limit and really stop it (also on Windows).

Usage: python run_limited.py LIMIT_SECONDS script.py [args...]
Output of the script is passed through; on timeout a marker line is printed and the exit
code is 124 (as with GNU timeout)."""
import subprocess
import sys

limit = float(sys.argv[1])
cmd = [sys.executable, "-X", "utf8"] + sys.argv[2:]
p = subprocess.Popen(cmd)
try:
    rc = p.wait(timeout=limit)
except subprocess.TimeoutExpired:
    p.kill()
    p.wait()
    sys.stdout.flush()
    print(f"# STOPPED after {limit:g} s (output above is partial)", flush=True)
    rc = 124
sys.exit(rc)
