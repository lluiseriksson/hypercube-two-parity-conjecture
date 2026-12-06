#!/usr/bin/env python3
"""Generate publication-quality vector PDF + PNG figure for Two-Parity Inducibility E(d, i)."""
import math
import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.0,
})

out_dir = pathlib.Path(__file__).resolve().parent.parent / "paper" / "figures"
out_dir.mkdir(parents=True, exist_ok=True)

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.1), dpi=220)
fig.subplots_adjust(wspace=0.28, left=0.07, right=0.98, top=0.88, bottom=0.14)

# Panel (a): Exact finite-n convergence Lambda(E(d,i), n)/(C(n,d) 2^(n-d)) -> lambda(E(d,i))
ns = np.arange(5, 41)
series = [
    (5, 2, 5/8, r"$E(5,2) \to \frac{5}{8}$ (balanced, $x^*=\frac{1}{2}$)", "#1b6b3a", "-", "o"),
    (6, 2, 15/32, r"$E(6,2) \to \frac{15}{32}$ (balanced, $x^*=\frac{1}{2}$)", "#1d5b96", "--", "s"),
    (5, 1, 5/12, r"$E(5,1) \to \frac{5}{12}$ (asymmetric, $x^*=\frac{3-\sqrt{3}}{6}$)", "#b55a14", "-", "^"),
    (6, 1, (10*math.sqrt(10)-28)/9, r"$E(6,1) \to \frac{10\sqrt{10}-28}{9} \notin \mathbb{Q}$ (1st irrational)", "#8c1d40", "-", "D"),
    (7, 2, 28/81, r"$E(7,2) \to \frac{28}{81}$ (asymmetric, $x^*=\frac{1}{3}$)", "#5a3d8a", "-.", "v"),
]

def exact_finite_density(n, d, i):
    j = d - i
    best = 0
    for m in range(1, n):
        v = math.comb(m, i) * math.comb(n - m, j)
        if i != j:
            v += math.comb(m, j) * math.comb(n - m, i)
        if v > best:
            best = v
    return best / math.comb(n, d)

for d, i, lim, label, col, ls, mk in series:
    n_sub = ns[ns >= d]
    ys = [exact_finite_density(int(n), d, i) for n in n_sub]
    ax1.plot(n_sub, ys, color=col, linestyle=ls, lw=1.8, marker=mk, markersize=3.2, markevery=4, label=label)
    ax1.axhline(lim, color=col, linestyle=":", lw=1.0, alpha=0.65)

ax1.set_title(r"(a) Exact finite-$n$ hypercube densities $\rho(E(d,i),n) = \Lambda(E(d,i),n)/(\binom{n}{d}2^{n-d})$")
ax1.set_xlabel(r"Hypercube dimension $n$")
ax1.set_ylabel(r"Exact finite density $\rho(E(d,i), n)$")
ax1.set_xlim(5, 40)
ax1.set_ylim(0.30, 0.92)
ax1.grid(True, linestyle="--", alpha=0.35)
ax1.legend(loc="upper right", framealpha=0.94)

# Panel (b): Exact asymptotic landscape f_{d,i}(x) for d=5, 6 highlighting symmetry breaking & irrationality
xs = np.linspace(0.001, 0.5, 400)
f52 = 10 * (xs**2 * (1 - xs)**3 + xs**3 * (1 - xs)**2)
f51 = 5 * (xs * (1 - xs)**4 + xs**4 * (1 - xs))
f61 = 6 * (xs * (1 - xs)**5 + xs**5 * (1 - xs))
f62 = 15 * (xs**2 * (1 - xs)**4 + xs**4 * (1 - xs)**2)

x51 = (3 - math.sqrt(3)) / 6
x61 = 0.5 - math.sqrt(-15 + 6 * math.sqrt(10)) / 6
y61 = (10 * math.sqrt(10) - 28) / 9

ax2.plot(xs, f52, color="#1b6b3a", lw=2.0, label=r"$E(5,2)$: max $= \frac{5}{8}$ at $x^*=\frac{1}{2}$")
ax2.plot(xs, f62, color="#1d5b96", lw=1.8, ls="--", label=r"$E(6,2)$: max $= \frac{15}{32}$ at $x^*=\frac{1}{2}$")
ax2.plot(xs, f51, color="#b55a14", lw=2.0, label=rf"$E(5,1)$: max $= \frac{{5}}{{12}}$ at $x^*\approx {x51:.4f}$")
ax2.plot(xs, f61, color="#8c1d40", lw=2.0, label=rf"$E(6,1)$: max $\approx {y61:.5f} \notin \mathbb{{Q}}$ at $x^*\approx {x61:.4f}$")

# Mark exact peaks
ax2.scatter([0.5, 0.5, x51, x61], [5/8, 15/32, 5/12, y61],
            color=["#1b6b3a", "#1d5b96", "#b55a14", "#8c1d40"], s=42, zorder=6, edgecolors="white", lw=0.8)

ax2.annotate(r"$\frac{5}{8}$ (Conj. 9.2 threshold)", xy=(0.5, 5/8), xytext=(0.22, 0.655),
             fontsize=8.0, color="#1b6b3a", fontweight="bold",
             arrowprops=dict(arrowstyle="->", color="#1b6b3a", lw=1.0))
ax2.annotate(r"$\frac{5}{12}$ (asymmetric)", xy=(x51, 5/12), xytext=(0.145, 0.495),
             fontsize=8.0, color="#b55a14", fontweight="bold",
             arrowprops=dict(arrowstyle="->", color="#b55a14", lw=1.0))
ax2.annotate(r"$\frac{10\sqrt{10}-28}{9} \notin \mathbb{Q}$", xy=(x61, y61), xytext=(0.015, 0.565),
             fontsize=8.0, color="#8c1d40", fontweight="bold",
             arrowprops=dict(arrowstyle="->", color="#8c1d40", lw=1.0))

ax2.set_title(r"(b) Symmetry breaking & first irrational optimum in $f_{d,i}(x)$")
ax2.set_xlabel(r"Bipartition weight $x = |P_1|/n \in (0, 1/2]$")
ax2.set_ylabel(r"Asymptotic density $f_{d,i}(x)$")
ax2.set_xlim(0.0, 0.52)
ax2.set_ylim(0.0, 0.72)
ax2.grid(True, linestyle="--", alpha=0.35)
ax2.legend(loc="lower right", framealpha=0.94, fontsize=7.6)

fig.savefig(out_dir / "two_parity_inducibility.pdf")
fig.savefig(out_dir / "two_parity_inducibility.png", dpi=220)
print("SAVED figures to", out_dir)
