"""Replot the exact full-census trajectories. Run with Python 3.10+ and Matplotlib."""
import argparse
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

from mechanisms import INITIAL, MODELS, SWITCH, describe, observe, snapshots


STYLES = {
    "neutral": ("Neutral drift", "#41484f", "-", "o"),
    "sweep": ("Sweep", "#c45113", "-", "s"),
    "coexist": ("Coexistence", "#007659", "-", "^"),
    "replace": ("Replacement", "#964d82", (0, (3.2, 2.4)), "D"),
    "radiate": ("Radiation", "#0072ae", (0, (4.2, 1.7)), "v"),
}
PANELS = (
    (r"Mean branching balance  $B_\star$", (0, 0.6), [0, 0.2, 0.4, 0.6]),
    ("Mean fraction of pair weight at splits  F", (0, 0.6), [0, 0.2, 0.4, 0.6]),
    ("Mean evenness  C  among trees with splits", (0.5, 1), [0.5, 0.75, 1]),
    ("Probability of no split", (0, 0.8), [0, 0.2, 0.4, 0.6, 0.8]),
)


def draw():
    steps = list(range(33))
    series = {}
    for model in MODELS:
        series[model] = [
            describe(observe(law, sum(INITIAL)))[:4]
            for _, law in snapshots(model, steps, strength=3)
        ]

    plt.rcParams.update({
        "font.family": "sans-serif", "font.sans-serif": ["Arial", "DejaVu Sans"],
        "font.size": 8.5, "pdf.fonttype": 42, "svg.fonttype": "none",
        "axes.spines.top": False, "axes.spines.right": False, "axes.linewidth": 0.65,
        "xtick.major.width": 0.6, "ytick.major.width": 0.6,
        "xtick.major.size": 2.5, "ytick.major.size": 2.5,
        "axes.edgecolor": "#6b7277", "text.color": "#20272c",
        "xtick.color": "#49515a", "ytick.color": "#49515a",
    })
    fig, axes = plt.subplots(2, 2, figsize=(7.42, 5.55))
    fig.subplots_adjust(left=0.079, right=0.977, top=0.748, bottom=0.19,
                        hspace=0.57, wspace=0.24)
    fig.text(0.045, 0.956, "Branching balance through 32 Moran updates",
             fontsize=15, fontweight="bold")
    fig.text(0.045, 0.905, "Five mechanisms on one rooted tree   ·   N = 8, full census   ·   Strength = 3",
             fontsize=9, color="#4b565f")

    for index, (axis, (title, limits, ticks)) in enumerate(zip(axes.flat, PANELS)):
        axis.set_axisbelow(True)
        axis.grid(axis="y", color="#dce1e4", linewidth=0.45)
        axis.axvline(SWITCH, color="#869097", linewidth=0.7, linestyle=(0, (1.2, 2.4)))
        for model in MODELS:
            label, color, linestyle, marker = STYLES[model]
            # Stagger symbols so the identical pre-switch laws can both be read.
            offset = MODELS.index(model) % 4
            axis.plot(steps, [values[index] for values in series[model]], label=label,
                      color=color, linestyle=linestyle, linewidth=1.35, marker=marker,
                      markersize=2.8, markevery=(offset, 8), markeredgewidth=0.55,
                      markerfacecolor="white", clip_on=False)
        axis.set_xlim(0, 32)
        axis.set_xticks([0, 8, 16, 24, 32])
        bottom, top = limits
        margin = 0.025 * (top - bottom)
        axis.set_ylim(bottom - margin, top + margin)
        axis.set_yticks(ticks, [f"{value:g}" for value in ticks])
        axis.set_title(f"{'abcd'[index]}   {title}", fontsize=9.1, fontweight="bold",
                       loc="left", pad=7)
        if index >= 2:
            axis.set_xlabel("Moran update", fontsize=8.5)

    handles, labels = axes[0, 0].get_legend_handles_labels()
    fig.legend(handles, labels, loc="center left", bbox_to_anchor=(0.034, 0.848),
               ncol=5, frameon=False, handlelength=2.1, fontsize=8.5,
               columnspacing=1.55, handletextpad=0.55)
    fig.text(0.045, 0.079, "Lines join exact finite-state expectations or probabilities at every integer update.",
             fontsize=8.2)
    fig.text(0.045, 0.039, "Vertical guides mark the replacement model’s change of favoured lineage after update 8.",
             fontsize=8.2)
    return fig


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).with_name("五种机制的时间轨迹.pdf"))
    parser.add_argument("--alignment-json", type=Path,
                        help="optional physical layout audit, with nature-figure scripts on PYTHONPATH")
    args = parser.parse_args()
    fig = draw()
    if args.alignment_json:
        from audit_panel_alignment import require_matplotlib_panel_alignment
        require_matplotlib_panel_alignment(fig, json_out=args.alignment_json)
    fig.savefig(args.output, metadata={"Title": "Branching balance through 32 Moran updates"})
    plt.close(fig)


if __name__ == "__main__":
    main()
