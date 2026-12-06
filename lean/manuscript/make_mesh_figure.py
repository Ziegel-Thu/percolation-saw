"""Draw the three exact 4-by-3 mesh switches used in the proof."""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent
patterns = [
    ("A", [
        [(0, 3), (0, 2), (0, 1), (0, 0)],
        [(1, 3), (2, 3)],
        [(1, 0), (2, 0)],
    ]),
    ("B", [
        [(0, 3), (0, 2), (0, 1), (1, 1), (2, 1), (2, 0)],
        [(1, 3), (2, 3)],
        [(0, 0), (1, 0)],
    ]),
    ("C", [
        [(2, 3), (2, 2), (2, 1), (1, 1), (0, 1), (0, 0)],
        [(0, 3), (1, 3)],
        [(1, 0), (2, 0)],
    ]),
]
fig, axes = plt.subplots(1, 3, figsize=(8.2, 3.8))
colors = ["#174f87", "#237d60", "#b36b17"]
for ax, (name, paths) in zip(axes, patterns):
    for y in range(4):
        ax.plot([0, 2], [y, y], color="#d2d8df", lw=1.0, zorder=0)
    for x in range(3):
        ax.plot([x, x], [0, 3], color="#d2d8df", lw=1.0, zorder=0)
    for path, color in zip(paths, colors):
        xs, ys = zip(*path)
        ax.plot(xs, ys, color=color, lw=3.0, solid_capstyle="round", zorder=2)
    for x in range(3):
        for y in range(4):
            if (x, y) != (1, 2):
                ax.plot(x, y, "o", ms=4.4, color="#263546", zorder=3)
        ax.text(x, 3.20, rf"$a_{x+1}$", ha="center", va="bottom", fontsize=12)
        ax.text(x, -0.20, rf"$b_{x+1}$", ha="center", va="top", fontsize=12)
    ax.plot(1, 2, marker="x", ms=8.5, mew=1.8, color="#b23c3c", zorder=4)
    ax.set_title(name, fontsize=14, fontweight="bold", pad=7)
    ax.set_xlim(-0.35, 2.35)
    ax.set_ylim(-0.50, 3.58)
    ax.set_aspect("equal")
    ax.axis("off")
fig.subplots_adjust(left=.025, right=.975, top=.90, bottom=.08, wspace=.25)
fig.savefig(HERE / "mesh_switch.pdf", bbox_inches="tight")
plt.close(fig)
