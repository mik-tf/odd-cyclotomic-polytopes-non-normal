#!/usr/bin/env python3
"""Entry point in figures/ that builds fig1_canonical_slices.pdf, fig2_bernstein_simplex.pdf,
fig3_verification_ladder.pdf, and intro/figures/fig1_canonical_slices.pdf via ../make_figures.py."""
from pathlib import Path
import shutil
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import make_figures  # noqa: E402


def main():
    make_figures.make_fig1()
    make_figures.make_fig2()
    make_figures.make_fig3()
    intro_fig = ROOT / "intro" / "figures" / "fig1_canonical_slices.pdf"
    intro_fig.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(ROOT / "figures" / "fig1_canonical_slices.pdf", intro_fig)
    print("Synced figures/fig1_canonical_slices.pdf -> intro/figures/fig1_canonical_slices.pdf")


if __name__ == "__main__":
    main()
