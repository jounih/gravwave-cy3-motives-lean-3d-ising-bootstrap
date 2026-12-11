"""Draw both figures from the same authenticated data used by the manuscript."""

import argparse
from fractions import Fraction
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import MaxNLocator
from verify_paper import sources

HERE = Path(__file__).resolve().parent
BLUE, RED, INK = "#17657c", "#b54b28", "#202935"


def save(fig, path):
    fig.savefig(
        path,
        bbox_inches="tight",
        pad_inches=0.07,
        metadata={"CreationDate": None, "ModDate": None},
    )
    plt.close(fig)


def draw(out):
    data = sources()
    out.mkdir(exist_ok=True)
    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "font.size": 9,
            "pdf.fonttype": 42,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "axes.labelcolor": INK,
        }
    )
    fig, (ax, bx) = plt.subplots(
        1, 2, figsize=(7, 2.9), width_ratios=[2.4, 1], layout="constrained"
    )
    scans = sorted(
        (float(k), v["bracket"]) for k, v in data["1018/refinement"]["scans"].items()
    )
    xs = [x for x, _ in scans]
    lo, hi = zip(*(bounds for _, bounds in scans))
    ax.fill_between(xs, lo, hi, color=BLUE, alpha=0.23)
    ax.plot(
        xs, [(a + b) / 2 for a, b in zip(lo, hi)], color=BLUE, lw=1.2, marker=".", ms=3
    )
    ax.scatter(
        0.5181489,
        1.412625,
        marker="x",
        color=RED,
        zorder=5,
        label="Mixed-correlator benchmark",
    )
    ax.legend(frameon=False, loc="lower right", fontsize=8)
    ax.set(
        xlabel=r"External dimension $\Delta_\sigma$",
        ylabel=r"Scalar gap $\Delta_\epsilon$",
        title="Order-13 finite-grid transition",
    )
    ax.xaxis.set_major_locator(MaxNLocator(5))
    vals = [
        float(Fraction(data["1018/certified_bounds"]["curve"]["0.5181489"])),
        float(Fraction(data["1024/crossing"]["strict_cut"])),
        sum(dict(scans)[0.5181489]) / 2,
    ]
    for y, label, color in zip(
        vals,
        ["Cubic   2.61473", "Seventh   1.84", "Grid   1.413–1.414"],
        [INK, BLUE, RED],
    ):
        bx.hlines(y, 0, 1, color=color, lw=2)
        bx.text(0.02, y + 0.055, label, color=color, fontsize=9)
    bx.set(
        xlim=(0, 1), ylim=(1.3, 2.86), xticks=[], title=r"At $\Delta_\sigma=0.5181489$"
    )
    bx.spines["bottom"].set_visible(False)
    save(fig, out / "ising.pdf")

    fig, ax = plt.subplots(figsize=(6.7, 3.4), layout="constrained")
    slices = data["1024/frobenius"]["slices"]
    banana = data["1018/arithmetic"]["cy"]["-1/7"]
    primes = sorted({r["p"] for s in slices.values() for r in s["rows"]} | set(map(int, banana)))
    labels = list(slices) + ["Banana"]
    witnesses, reducible = [], []
    for y, s in enumerate(slices.values()):
        for row in s["rows"]:
            marks = witnesses if row["irreducible_over_Q"] else reducible
            marks.append((primes.index(row["p"]), y))
    reducible.extend((primes.index(int(p)), len(slices)) for p in banana)
    for marks, label, fill in [(witnesses, "Irreducible", BLUE), (reducible, "Reducible", "white")]:
        ax.scatter(*zip(*marks), marker="s", s=22, facecolor=fill, edgecolor=BLUE, lw=.8, label=label)
    ax.set(xticks=range(len(primes)), xticklabels=primes, yticks=range(len(labels)), yticklabels=labels,
           xlabel="Prime (blank cells denote excluded primes)", ylabel="Kinematic slice x")
    ax.tick_params(axis="x", labelsize=8)
    ax.invert_yaxis()
    ax.axhline(len(slices)-.5, lw=.6, color=INK)
    ax.legend(loc="lower center", bbox_to_anchor=(.5, 1), ncol=2, frameon=False)
    save(fig, out / "traces.pdf")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, default=HERE / "figures")
    draw(parser.parse_args().out)
