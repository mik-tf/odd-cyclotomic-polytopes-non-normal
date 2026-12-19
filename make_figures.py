#!/usr/bin/env python3
"""Generate the three publication-grade vector figures for Non-normality of all odd cyclotomic polytopes (Full Odd Beck-Hosten Theorem)."""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

OUT_DIR = Path(__file__).resolve().parent / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.5,
    "pdf.fonttype": 42,
    "axes.spines.top": False,
    "axes.spines.right": False,
})


def make_fig1():
    """Figure 1: Side-by-side 5x5 collapsed slices S_bg (B4) and active S4[0,0] with orbit labels."""
    fig, axes = plt.subplots(1, 2, figsize=(8.2, 3.6), dpi=300)

    # Colors: negative red, positive blue, zero (complement) soft cream/green
    col_map = {
        -2: "#b2182b",
        -1: "#ef8a62",
         0: "#f7f7f2",
         1: "#67a9cf",
         2: "#2166ac",
    }
    txt_col = {-2: "white", -1: "#1a1a1a", 0: "#2b5c3f", 1: "#1a1a1a", 2: "white"}

    row_labels = [r"$I_0$ ($j$)", r"$I_1$ ($j$)", r"$I_2$ ($j$)", r"$I_3$ ($j$)", r"$I_4$ ($Q{-}4j$)"]
    col_labels = [r"$J_0$", r"$J_1$", r"$J_2$", r"$J_3$", r"$J_4$"]

    # Panel A: S_bg (B_{j,m})
    A_bg = np.array([
        [-1,  0,  0,  0,  0],
        [ 0, -1,  0,  0,  0],
        [ 0,  0,  1,  0,  0],
        [ 0,  0,  0,  1,  0],
        [ 0,  0,  0,  0,  0],
    ])
    O_bg = [
        ["-1", "u", "v", "v", "p"],
        ["u", "-1", "v", "v", "p"],
        ["v", "v", "+1", "u", "p"],
        ["v", "v", "u", "+1", "p"],
        ["q", "q", "q", "q", "z"],
    ]

    # Panel B: Active slice S4[0,0] (r=[+1,0,-1,0,0], c=[0,+1,0,-1,0])
    A_act = np.array([
        [ 0,  2,  1,  0,  1],
        [ 0,  0,  0, -1,  0],
        [-1,  0,  0, -2, -1],
        [ 0,  1,  0,  0,  0],
        [ 0,  1,  0, -1,  0],
    ])
    O_act = [
        [r"$d_1$", "+2", "+1", r"$e_1$", "+1"],
        [r"$f_1$", r"$d_2$", r"$e_2$", "-1", r"$p_0$"],
        ["-1", r"$e_1$", r"$d_1$", "-2", "-1"],
        [r"$e_2$", "+1", r"$f_1$", r"$d_2$", r"$p_0$"],
        [r"$q_0$", "+1", r"$q_0$", "-1", r"$z_0$"],
    ]

    panels = [
        (axes[0], A_bg, O_bg, r"(a) Background slice $S_{\mathrm{bg}}$ ($P - 4k$ copies)"),
        (axes[1], A_act, O_act, r"(b) Active slice $S_{00}$ ($r=(+1,0,-1,0,0)$, $c=(0,+1,0,-1,0)$)"),
    ]

    for ax, Amat, Omat, title in panels:
        ax.set_xlim(0, 5)
        ax.set_ylim(0, 5)
        ax.invert_yaxis()
        ax.set_aspect("equal")
        for r in range(5):
            for c in range(5):
                val = int(Amat[r, c])
                rect = Rectangle((c, r), 1, 1, facecolor=col_map[val], edgecolor="#444444", linewidth=0.8)
                ax.add_patch(rect)
                lbl = Omat[r][c]
                weight = "bold" if val != 0 else "normal"
                ax.text(c + 0.5, r + 0.5, lbl, ha="center", va="center",
                        color=txt_col[val], fontsize=9.5, fontweight=weight)
        # Highlight 4x4 core vs tail border
        ax.plot([4, 4], [0, 5], color="#111111", linewidth=1.8)
        ax.plot([0, 5], [4, 4], color="#111111", linewidth=1.8)
        ax.set_xticks(np.arange(5) + 0.5)
        ax.set_xticklabels(col_labels)
        ax.set_yticks(np.arange(5) + 0.5)
        ax.set_yticklabels(row_labels)
        ax.tick_params(length=0)
        ax.set_title(title, pad=8)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(OUT_DIR / "fig1_canonical_slices.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2():
    """Figure 2: Prime ratios rho(p) in [1/7, 1/5] and minimum closed-form entry X across simplex."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.2, 3.3), dpi=300)

    # Panel (a): rho(p) = floor(p/5) / p for all primes 5 <= p <= 101
    def is_prime(n):
        return n >= 2 and all(n % d != 0 for d in range(2, int(n**0.5) + 1))

    primes = [p for p in range(5, 102) if is_prime(p)]
    rhos = [(p // 5) / p for p in primes]
    ax1.axhspan(1/7, 1/5, color="#e6f2e6", alpha=0.85, zorder=0, label=r"Simplex band $[1/7, 1/5]$")
    ax1.axhline(1/5, color="#2b5c3f", linestyle="--", linewidth=1.0)
    ax1.axhline(1/7, color="#2b5c3f", linestyle="--", linewidth=1.0)
    ax1.plot(primes, rhos, "-o", color="#1f4e79", markersize=4.0, linewidth=1.1, zorder=3)
    for p_ann, dx, dy in ((5, 2, -0.004), (7, 2, 0.002), (11, 2, 0.003), (13, 2, -0.006)):
        ax1.annotate(f"p={p_ann}", xy=(p_ann, (p_ann//5)/p_ann), xytext=(p_ann+dx, (p_ann//5)/p_ann+dy),
                     fontsize=7.8, color="#1f4e79")
    ax1.set_xlim(2, 105)
    ax1.set_ylim(0.125, 0.215)
    ax1.set_xlabel("Prime $p$")
    ax1.set_ylabel(r"Block density $\rho(p) = \lfloor p/5 \rfloor / p$")
    ax1.set_title(r"(a) Every prime $p \geq 5$ lands inside $[1/7, 1/5]$")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.9)

    # Panel (b): min_{1..13} X(a, b, g) along 1D slices of simplex 1/7 <= a <= b <= g <= 1/5
    def min_entry(a, b, g):
        vals = [
            (2*a*b - 2*a*g + b*g)/(4*a*b*g),
            (b*g + 2*a*g - 2*a*b)/(4*a*b*g),
            (2*a*b + 2*a*g - b*g)/(4*a*b*g),
            (23*a*b*g + 10*a*b + 10*a*g - 4*a + 13*b*g - 4*b - 4*g + 1)/(12*a*b*g),
            (2*b + 1)/(6*b),
            (8*a*b + 4*a + 4*b - 1)/(12*a*b),
            (2*g + 1)/(6*g),
            (8*a*g + 4*a + 4*g - 1)/(12*a*g),
            (2 - 3*a)/(2*(1 - 4*a)),
            (-23*a*b*g - 16*a*b - 16*a*g + 4*a + 2*b*g + 4*b + 4*g - 1)/(12*b*g*(1 - 4*a)),
            1/3,
            3/4,
            (2*a + 1)/(6*a),
        ]
        return min(vals)

    ts = np.linspace(0, 1, 200)
    # Three extremal rays across the simplex:
    # 1. Diagonal a = b = g from 1/7 to 1/5
    diag = [min_entry(1/7 + t*(1/5 - 1/7), 1/7 + t*(1/5 - 1/7), 1/7 + t*(1/5 - 1/7)) for t in ts]
    # 2. Edge a = 1/7, b = 1/7, g from 1/7 to 1/5
    edge1 = [min_entry(1/7, 1/7, 1/7 + t*(1/5 - 1/7)) for t in ts]
    # 3. Edge a = 1/7, b = g from 1/7 to 1/5
    edge2 = [min_entry(1/7, 1/7 + t*(1/5 - 1/7), 1/7 + t*(1/5 - 1/7)) for t in ts]

    ax2.plot(ts, diag, color="#1f4e79", linewidth=1.8, label=r"Diagonal $a = b = g$")
    ax2.plot(ts, edge1, color="#b2182b", linewidth=1.6, linestyle="--", label=r"Edge $a = b = 1/7$, $g \in [1/7, 1/5]$")
    ax2.plot(ts, edge2, color="#2b5c3f", linewidth=1.6, linestyle=":", label=r"Edge $a = 1/7$, $b = g \in [1/7, 1/5]$")
    ax2.axhline(1/6, color="#555555", linestyle="-.", linewidth=0.9, label=r"Global simplex floor $1/6$")
    ax2.set_xlim(0, 1)
    ax2.set_ylim(0.0, 0.42)
    ax2.set_xlabel("Simplex interpolation parameter $t$")
    ax2.set_ylabel(r"$\min_{1 \leq r \leq 13} X_r(a, b, g)$")
    ax2.set_title(r"(b) Strict positivity floor $\min X \geq 1/6 > 0$")
    ax2.legend(loc="lower left", frameon=True, framealpha=0.9, fontsize=7.6)

    fig.tight_layout(w_pad=2.0)
    fig.savefig(OUT_DIR / "fig2_bernstein_simplex.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig3():
    """Figure 3: Exact zero-float Q(zeta_m) verification ladder from C_385 to C_4199."""
    labels = [
        "385\n(5·7·11)", "455\n(5·7·13)", "715\n(5·11·13)", "1001\n(7·11·13)",
        "1105\n(5·13·17)", "1309\n(7·11·17)", "2431\n(11·13·17)", "4199\n(13·17·19)",
    ]
    phi = [240, 288, 480, 720, 768, 960, 1920, 3456]
    supp = [112, 128, 216, 272, 332, 368, 712, 1188]
    deg_h = [48, 56, 92, 120, 142, 160, 308, 522]

    x = np.arange(len(labels))
    w = 0.27

    fig, ax = plt.subplots(figsize=(8.2, 3.3), dpi=300)
    ax.bar(x - w, phi, width=w, color="#d0dce8", edgecolor="#1f4e79", linewidth=0.7, label=r"Dimension $\varphi(m)$")
    ax.bar(x, supp, width=w, color="#4e89ae", edgecolor="#1f4e79", linewidth=0.7, label=r"Tight face support $|S|$")
    ax.bar(x + w, deg_h, width=w, color="#b2182b", edgecolor="#67001f", linewidth=0.7, label=r"Witness degree $h$ ($\alpha \in h C_m$)")

    ax.set_yscale("log")
    ax.set_ylim(20, 7000)
    ax.set_xticks(x)
    ax.set_xticklabels(labels, fontsize=8.0)
    ax.set_ylabel("Count (log scale)")
    ax.set_title(r"Zero-float $\mathbb{Q}(\zeta_m)$ verification ladder (8/8 exact pass via exact cyclotomic verifier, $d = 2$)")
    ax.legend(loc="upper left", frameon=True, framealpha=0.9)
    ax.grid(axis="y", linestyle=":", alpha=0.5)

    fig.tight_layout()
    fig.savefig(OUT_DIR / "fig3_verification_ladder.pdf", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 vector PDF figures in", OUT_DIR)
