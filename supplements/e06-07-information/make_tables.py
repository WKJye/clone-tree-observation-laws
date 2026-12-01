"""Typeset the archived finite-state output; all entries come from the enumeration."""
from decimal import Decimal
from pathlib import Path

HERE = Path(__file__).resolve().parent
CERT = HERE / "certificates"
DEST = HERE / "tables"
NAMES = {"neutral": "Neutral", "sweep": "Sweep", "coexist": "Coexistence",
         "replace": "Replacement", "radiate": "Radiation"}
FEATURES = {"FC": r"$B_\star$ or $(F,C)$", "base": "$L$", "base+FC": "$L,F,C$",
            "base+J": "$L,J^1$", "base+J+FC": "$L,J^1,F,C$"}

def blocks(name, start):
    groups = {}
    rows = {}
    for line in (CERT / (name + ".txt")).read_text().splitlines():
        if line.startswith(start):
            rows = {}
            groups[line] = rows
        elif line and line.split()[0] in set(NAMES) | set(FEATURES) | {"base+J+B", "base+J+B+FC"}:
            name, *values = line.split()
            rows[name] = [Decimal(v) if v != "NA" else None for v in values]
    return groups

def write(name, rows):
    DEST.mkdir(exist_ok=True)
    with (DEST / (name + ".tex")).open("w") as out:
        for row in rows:
            print(" & ".join(row) + r" \\", file=out)

def main():
    five = blocks("five-models", "t=")
    full = five["t=16 sample=8"]
    half = five["t=16 sample=4"]
    long = next(iter(blocks("panel", "two snapshots").values()))
    cases = (full, half, long)
    write("information", ([tex, *[f"{g[key][0]:.5f} ({g[key][1]:.5f})" for g in cases]]
                          for key, tex in FEATURES.items()))
    write("mechanisms", ([label, *[f"{full[key][i]:.4f}" for i in (0, 1, 2, 3)],
                          f"{half[key][3]:.4f}"] for key, label in NAMES.items()))
    rows = []
    for m in (8, 4):
        for header, values in blocks(f"grid-m{m}", "grid=").items():
            h = "0.01" if "1/100 " in header else "0.05"
            before, after = values["base+J"], values["base+J+FC"]
            rows.append([str(m), h, f"{before[0]:.5f}", f"{after[0]:.5f}",
                         f"{after[1]-before[1]:.5f}"])
    write("grid", rows)

if __name__ == "__main__":
    main()
