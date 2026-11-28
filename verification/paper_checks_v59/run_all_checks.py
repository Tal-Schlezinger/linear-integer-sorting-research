"""run_all_checks.py -- run every check script of the note in turn (revision 2: check_r2.py added;
revision 3: check_r3.py added).

For each script check_X.py the output goes to out_X.txt, followed by a line 'exit <code>'.
A summary with exit codes and wall-clock times is written to out_run_all.txt.
"""
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPTS = ["check_d6.py", "check_propk.py", "check_propk_within.py", "check_sorts.py",
           "check_bprime.py", "check_bprime_real.py", "check_numeric.py", "check_r1.py", "check_r2.py",
           "check_r3.py"]


def main():
    lines = []
    for sc in SCRIPTS:
        name = sc[len("check_"):-len(".py")]
        out = os.path.join(HERE, f"out_{name}.txt")
        t0 = time.time()
        with open(out, "w", encoding="utf-8", newline="\n") as fh:
            p = subprocess.run([sys.executable, "-B", sc], cwd=HERE, stdout=fh, stderr=subprocess.STDOUT)
        with open(out, "a", encoding="utf-8", newline="\n") as fh:
            fh.write(f"exit {p.returncode}\n")
        lines.append(f"{sc}: exit {p.returncode}, {time.time() - t0:.1f} s")
        print(lines[-1], flush=True)
    with open(os.path.join(HERE, "out_run_all.txt"), "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
