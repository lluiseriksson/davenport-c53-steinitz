#!/usr/bin/env python3
"""Generate clean publication-grade vector PDF figures for Paper #12."""
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

os.makedirs("paper/figures", exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.labelsize": 11,
    "axes.titlesize": 11.5,
    "legend.fontsize": 9,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "figure.dpi": 300,
})

# =========================================================================
# Figure 1: Normalized interpolation curve s_{<= (1 + rho)p}(C_p^3) / p
#           Xiang (2026) vs. Our 2-Pack Steinitz-Exchange (Theorem 1)
#           + 4-step Freeze-Schmid staircase
# =========================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))

rho = np.linspace(0.0, 0.5, 500)
y_xiang = 19.0 - 8.0 * rho
y_steinitz = np.maximum(18.0 - 8.0 * rho, 19.0 - 17.0 * rho)

ax1.plot(rho, y_xiang, linestyle="--", linewidth=2.0, color="#c0392b",
         label=r"Xiang (2026): $19 - 8\rho$ ($J^2$-factor)")
ax1.plot(rho, y_steinitz, linewidth=2.4, color="#1f4e79",
         label=r"Theorem 1: $\max(18 - 8\rho,\; 19 - 17\rho)$")
ax1.fill_between(rho, y_steinitz, y_xiang, color="#a9cce3", alpha=0.38,
                 label=r"Uniform gain (up to $-p$ on $[1/9, 1/2]$)")

# Mark knee rho = 1/9 and 4 optimal Freeze-Schmid points
rho_pts = [7/18, 19/81, 76/729, 563/13122]
y_pts = [max(18 - 8*r, 19 - 17*r) for r in rho_pts]
ax1.scatter(rho_pts, y_pts, color="#d35400", zorder=5, s=42,
            label=r"4-step Freeze--Schmid nodes $(\rho_1,\dots,\rho_4)$")
for idx, (rx, ry) in enumerate(zip(rho_pts, y_pts), 1):
    offset_y = 0.35 if idx != 3 else -0.55
    ax1.annotate(rf"$\rho_{idx}$", (rx, ry), xytext=(rx + 0.015, ry + offset_y),
                 fontsize=9, color="#b03a00", fontweight="bold")

ax1.axvline(1/9, color="#7f8c8d", linestyle=":", linewidth=1.2)
ax1.text(1/9 + 0.01, 14.3, r"$\rho = \frac{1}{9}$", fontsize=9, color="#566573")

ax1.set_xlabel(r"Excess length fraction $\rho = r / p \in [0, 1/2]$")
ax1.set_ylabel(r"Asymptotic threshold $s_{\leq (1+\rho)p}(C_p^3) / p$")
ax1.set_title(r"(a) Interpolation Curve Comparison ($p \to \infty$)")
ax1.set_xlim(0, 0.5)
ax1.set_ylim(13.8, 19.6)
ax1.grid(True, linestyle=":", alpha=0.45)
ax1.legend(loc="lower left", frameon=True, framealpha=0.92)

# Panel (b): Local multi-zero-sum slope A(p)/(p-1) across primes p
primes = [5, 7, 11, 13, 17, 19, 23, 29, 37, 53, 101]
A_xiang_alg = [21, 33, 60, 73, 99, 112, 138, 177, 229, 333, 651]
A_ours_full = [16, 32, 57, 69, 94, 107, 131, 170, 221, 322, 621]
A_ours_alg  = [20, 33, 57, 69, 94, 107, 131, 170, 221, 322, 621]

r_xiang = [a / (p - 1) for a, p in zip(A_xiang_alg, primes)]
r_ours  = [a / (p - 1) for a, p in zip(A_ours_full, primes)]

x_idx = np.arange(len(primes))
ax2.plot(x_idx, r_xiang, "s--", color="#c0392b", linewidth=1.8, markersize=5.5,
         label=r"Xiang (2026) pure alg. ($\to 355/54 \approx 6.574$)")
ax2.plot(x_idx, r_ours, "o-", color="#1f4e79", linewidth=2.2, markersize=6.0,
         label=r"This work ($\to 82283/13122 \approx 6.271$)")
ax2.axhline(355/54, color="#c0392b", linestyle=":", linewidth=1.1, alpha=0.75)
ax2.axhline(82283/13122, color="#1f4e79", linestyle=":", linewidth=1.1, alpha=0.75)

ax2.set_xticks(x_idx)
ax2.set_xticklabels([str(p) for p in primes])
ax2.set_xlabel(r"Prime $p$")
ax2.set_ylabel(r"Normalized multi-zero-sum constant $A(p)/(p - 1)$")
ax2.set_title(r"(b) Local & Asymptotic Multi-Zero-Sum Slope $A(p)/(p-1)$")
ax2.set_ylim(3.7, 6.85)
ax2.grid(True, linestyle=":", alpha=0.45)
ax2.legend(loc="lower right", frameon=True, framealpha=0.92)

plt.tight_layout()
plt.savefig("paper/figures/fig1_steinitz_curve.pdf", bbox_inches="tight")
plt.close()

# =========================================================================
# Figure 2: Global C_53 bottleneck landscape across top composite n >= 2
# =========================================================================
fig, ax = plt.subplots(figsize=(9.5, 4.1))

labels = [
    r"$n=77$" + "\n" + r"$(7\cdot 11)$",
    r"$n=143$" + "\n" + r"$(11\cdot 13)$",
    r"$n=1001$" + "\n" + r"$(7\cdot 11\cdot 13)$",
    r"$n=35$" + "\n" + r"$(5\cdot 7)$",
    r"$n=91$" + "\n" + r"$(7\cdot 13)$",
    r"$n=385$" + "\n" + r"$(5\cdot 7\cdot 11)$",
    r"$n=45$" + "\n" + r"$(3^2\cdot 5)$",
    r"$n=715$" + "\n" + r"$(5\cdot 11\cdot 13)$",
    r"$Q \geq 17$" + "\n" + r"(all others)",
]
vals_full = [62/19, 463/142, 3257/1000, 55/17, 29/9, 307/96, 35/11, 2267/714, 3 + 4.28/17]
vals_noreiher = [249/76, 463/142, 817/250, 55/17, 97/30, 3 + 20/96, 35/11, 2267/714, 3 + 4.28/17]

x = np.arange(len(labels))
w = 0.36
bars1 = ax.bar(x - w/2, vals_full, width=w, color="#1f4e79", edgecolor="#153554",
               label=r"Full unconditional (Thms.\ 1--5): $\max = 62/19 \approx 3.2632$")
bars2 = ax.bar(x + w/2, vals_noreiher, width=w, color="#5dade2", edgecolor="#2e86c1",
               label=r"Without Reiher/Dickson ($A(7)=33$): $\max = 249/76 \approx 3.2763$")

ax.axhline(56/17, color="#c0392b", linestyle="--", linewidth=1.8,
           label=r"Xiang (2026) unconditional record: $56/17 \approx 3.2941$")
ax.axhline(233/71, color="#e67e22", linestyle="-.", linewidth=1.7,
           label=r"Xiang (2026) conditional ($\eta_5 \leq 33$): $233/71 \approx 3.2817$")
ax.axhline(62/19, color="#1f4e79", linestyle=":", linewidth=1.4)

for b in bars1[:4]:
    h = b.get_height()
    ax.text(b.get_x() + b.get_width()/2, h + 0.0025, f"{h:.4f}",
            ha="center", va="bottom", fontsize=7.8, color="#153554", fontweight="bold")

ax.set_xticks(x)
ax.set_xticklabels(labels)
ax.set_ylabel(r"Upper bound on $(D(C_n^3) - 1) / (n - 1)$")
ax.set_title(r"Global $C_{53}$ Bottleneck Profile Across All $n \geq 2$ (239 Divisors of $720720$ + $Q \geq 17$)")
ax.set_ylim(3.14, 3.315)
ax.grid(True, axis="y", linestyle=":", alpha=0.45)
ax.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=8.5)

plt.tight_layout()
plt.savefig("paper/figures/fig2_bottlenecks.pdf", bbox_inches="tight")
plt.close()
print("FIGURES_GENERATED_OK")

