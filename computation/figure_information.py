"""Plot the Fisher information of both observations for the five published designs."""
from pathlib import Path
import csv
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from selection import information

root = Path(__file__).resolve().parents[1]
designs = [(4,12,1), (4,12,40), (24,12,40), (24,48,40), (47,12,40)]
values = [information(48, *design) for design in designs]
table = root / "certificates/information.csv"
with table.open("w") as out:
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(("N", "k", "m", "D", "endpoint_information", "read_information"))
    for design, row in zip(designs, values):
        writer.writerow((48, *design, format(float(row["endpoint"]), ".14g"),
                         format(float(row["reads"]), ".14g")))
fig, ax = plt.subplots(figsize=(5.5,2.7))
fig.subplots_adjust(left=.19, right=.96, bottom=.22, top=.80)
for i, row in enumerate(values):
    x = [float(row["reads"]), float(row["endpoint"])]
    ax.plot(x, [i, i], color="#9ea5aa", lw=1.15, zorder=1)
    ax.scatter(x[0], i, label="Pooled reads" if i==0 else None, c="#21647d", s=30)
    ax.scatter(x[1], i, label="Whole endpoint" if i==0 else None,
               facecolors="white", edgecolors="#8a411d", marker="s", s=32)
ax.set_yticks(range(len(designs)), [f"{k}, {m}, {d}" for k,m,d in designs])
ax.set_yticks([], minor=True)
ax.invert_yaxis()
ax.set_xscale("log")
ax.set_xlabel("Fisher information per population")
ax.set_ylabel("$(k,m,D)$")
ax.grid(axis="x", color="#dce0e2", lw=.6)
ax.spines[["top","right"]].set_visible(False)
ax.legend(loc="lower right", bbox_to_anchor=(1,1.02), ncol=2, frameon=False, fontsize=8)
plt.rcParams["pdf.fonttype"] = 42
fig.savefig(root / "manuscript/figures/information.pdf",
            metadata={"CreationDate":None,"ModDate":None})
