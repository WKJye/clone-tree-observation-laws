"""Recompute the finite enumerations with Python 3.10+ and check archived outputs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CODE = HERE / "computation" / "E06-07"
CASES = {
    "metric-examples": ("verify_metrics.py",),
    "five-models": ("mechanisms.py", "--times", "0", "4", "8", "16", "32", "--sample", "4"),
    "census-tv": ("mechanisms.py", "--times", "16", "--sample", "8", "--pairs"),
    "panel": ("mechanisms.py", "--panel", "8", "16", "--sample", "4"),
    "partitions-m4": ("mechanisms.py", "--sample", "4", "--fibers"),
    "partitions-m8": ("mechanisms.py", "--sample", "8", "--fibers"),
    "grid-m4": ("mechanisms.py", "--times", "16", "--sample", "4", "--grid", ".01", ".05"),
    "grid-m8": ("mechanisms.py", "--times", "16", "--sample", "8", "--grid", ".01", ".05"),
    "neutral-atoms": ("mechanisms.py", "--times", "1", "--sample", "4", "--law", "neutral"),
    **{f"strength-{s}": ("mechanisms.py", "--times", "32", "--sample", "8", "--strength", str(s))
       for s in (0, 1, 6)},
}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", type=Path, help="write reference files in this directory")
    args = parser.parse_args()
    reference = HERE / "certificates"
    if args.write:
        args.write.mkdir(parents=True, exist_ok=True)

    def run(item):
        name, (script, *flags) = item
        data = subprocess.check_output([sys.executable, "-B", CODE / script, *flags])
        data = data.rstrip(b"\n") + b"\n"
        filename = name + ".txt"
        if args.write:
            (args.write / filename).write_bytes(data)
        elif data != (reference / filename).read_bytes():
            raise ValueError(f"Recomputed output differs: {filename}")
        return filename

    with ThreadPoolExecutor(max_workers=3) as pool:
        for name in pool.map(run, CASES.items()):
            print(name, flush=True)

if __name__ == "__main__":
    main()
