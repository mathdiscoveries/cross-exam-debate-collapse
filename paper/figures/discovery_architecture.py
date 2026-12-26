"""Figure 1: Discovery and proof architecture of the 15 Lean-checked theorems.

Standalone: draws the four-pillar dependency diagram without importing compute.
Writes discovery_architecture.png (7.60 in x 2.48 in at 300 DPI) next to script.
"""

# Standard Library
import os

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.patches as patches  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
plt.rcParams.update({
    'font.size': 7.5,
    'font.family': 'serif',
    'mathtext.fontset': 'cm',
})


def box(ax, x, y, w, h, title, body, fc, ec, title_color='#102030', ls='-',
        lw=1.0, title_fs=7.0, body_fs=6.2, title_pad=0.022, body_y_frac=0.37):
    rect = patches.FancyBboxPatch(
        (x, y), w, h,
        boxstyle='round,pad=0.008,rounding_size=0.015',
        facecolor=fc, edgecolor=ec, linewidth=lw, linestyle=ls, zorder=3,
    )
    ax.add_patch(rect)
    ax.text(x + w / 2, y + h - title_pad, title, ha='center', va='top',
            fontsize=title_fs, fontweight='bold', color=title_color, zorder=4)
    if body:
        ax.text(x + w / 2, y + h * body_y_frac, body, ha='center', va='center',
                fontsize=body_fs, color='#222222', linespacing=1.22, zorder=4)


def arrow(ax, x0, y0, x1, y1, color='#445566', ls='-', lw=0.95):
    ax.annotate(
        '', xy=(x1, y1), xytext=(x0, y0),
        arrowprops=dict(
            arrowstyle='-|>,head_length=0.42,head_width=0.20',
            color=color, lw=lw, ls=ls, shrinkA=0, shrinkB=0,
        ),
        zorder=2,
    )


def main() -> None:
    fig, ax = plt.subplots(figsize=(7.60, 2.48))
    ax.set_xlim(0.0, 1.0)
    ax.set_ylim(0.0, 1.0)
    ax.axis('off')

    # Top motivation box (dashed: not a proof step; spans all 4 pillars cleanly)
    box(ax, 0.015, 0.855, 0.97, 0.125,
        'Exact rational exploration & adversarial falsification (motivation only)',
        'Small-depth dynamic programming and exact Markov checks suggested all '
        'four laws; none enters any proof step.',
        fc='#f6f7f9', ec='#6c7a89', title_color='#34495e', ls='--', lw=0.9,
        title_fs=7.3, body_fs=6.5, title_pad=0.018, body_y_frac=0.30)

    # Four pillars with clean horizontal spacing
    xs = [0.015, 0.265, 0.515, 0.765]
    pw = 0.220
    centers = [x + pw / 2 for x in xs]

    # Pillar 1: Part I Collapse (Navy)
    box(ax, xs[0], 0.510, pw, 0.260,
        'Part I: Majority & Radon LB',
        'Lem. 5 (supp.): $M_{2r-1}(q)\\leq C_r q^r$\n'
        'Thm. 6: Radon LB $(1/16)d^{-1/r}$\n'
        'Prop. 7 ($k=1$): $1/2, 1/3, 3/7$',
        fc='#edf3fa', ec='#1f4e79', title_color='#1f4e79')
    box(ax, xs[0], 0.195, pw, 0.250,
        'Part I: Spine & Schedule',
        'Thm. 8: Right-spine UB $\\Theta_r(d^{-1/r})$\n'
        'Thm. 9: $\\Omega(d\\log d)$ schedule LB\n'
        'Cor. 10: $r=\\max(1,\\lceil\\log_2 d\\rceil)$ ($\\geq 1/32$)',
        fc='#edf3fa', ec='#1f4e79', title_color='#1f4e79')

    # Pillar 2: Part II Non-monotonicity (Crimson)
    box(ax, xs[1], 0.510, pw, 0.260,
        'Part II: Threshold Limit',
        'Thm. 11: $V_d^{(\\infty),\\to}=1/4$ ($d\\geq 2$)\n'
        'across all bounded tie rules;\n'
        'Chebyshev limit $r\\to\\infty$',
        fc='#fdf0ef', ec='#b03a2e', title_color='#b03a2e')
    box(ax, xs[1], 0.195, pw, 0.250,
        'Part II: Paradox & Reversal',
        'Thm. 12 ($d=2,r\\geq 2$): witness UB\n'
        '$1/4 < V_2^{(2r-1),\\to} \\leq 1361/4096 < 1/3$\n'
        'Prop. 13 ($d=4,k=1$): UB $32657/131072$',
        fc='#fdf0ef', ec='#b03a2e', title_color='#b03a2e')

    # Pillar 3: Part III Leaky Isolation (Teal)
    box(ax, xs[2], 0.510, pw, 0.260,
        'Part III: Leaky Lower Bound',
        'Thm. 14: $M$-state cond.-prod.\n'
        'Telescoping + first $1/2$-crossing\n'
        '$\\max_t c_t(D) \\geq \\max(1/N, 1/(2M))$',
        fc='#ebf6f3', ec='#2e7d6f', title_color='#2e7d6f')
    box(ax, xs[2], 0.195, pw, 0.250,
        'Part III: Tightness',
        'Thm. 15 (disjoint false path):\n'
        'attains $\\max(1/N, 1/(2M))$;\n'
        'judge-first minimax equals $1/N$',
        fc='#ebf6f3', ec='#2e7d6f', title_color='#2e7d6f')

    # Pillar 4: Part IV Backtracking (Amber)
    box(ax, xs[3], 0.510, pw, 0.260,
        'Part IV: $P_{\\mathrm{BT}}$ Potential',
        'Prop. 16 (supp.): $<75d$ search q.\n'
        'Thm. 17: Drift $\\eta > 2/5$, win $\\geq 1/7$\n'
        'Universal $c_{\\neq} \\geq 1/84$',
        fc='#fef7eb', ec='#b9770e', title_color='#8a5607')
    box(ax, xs[3], 0.195, pw, 0.250,
        'Part IV: Directed Split',
        'Thm. 18: Monotone $c_{\\to} \\geq 1/112$\n'
        'Thm. 19: Non-monotone $f_d$ with\n'
        'root $0$, $\\leq (5d-1)/(2(d-2)^2)\\to 0$',
        fc='#fef7eb', ec='#b9770e', title_color='#8a5607')

    # Bottom Lean kernel bar (generous height, zero overlap)
    box(ax, 0.015, 0.018, 0.97, 0.125,
        'Pure-Kernel Lean 4 Verification (13 main + 2 supporting = 15 of 15 statements exact)',
        'All fifteen statements proved in pure-kernel Lean 4 '
        '(0 sorry outside Challenge.lean, 0 native_decide, standard axioms only).',
        fc='#f2f4f7', ec='#1f4e79', title_color='#102030', lw=1.1,
        title_fs=7.3, body_fs=6.5, title_pad=0.018, body_y_frac=0.30)

    # Dashed motivation arrows (originating cleanly inside top box bottom edge)
    for cx in centers:
        arrow(ax, cx, 0.847, cx, 0.778, color='#6c7a89', ls='--', lw=0.85)

    # Solid vertical logical dependence arrows ONLY where lower box depends on upper box:
    # Pillar 1 (Lem 5/Thm 6 -> Cor 10), Pillar 3 (Thm 14 -> Thm 15), Pillar 4 (Thm 17 -> Thm 18)
    # Note: Pillar 2 Thm 12/Prop 13 do NOT depend on Thm 11 (only compared in prose after proof)!
    for idx, col in [(0, '#1f4e79'), (2, '#2e7d6f'), (3, '#b9770e')]:
        arrow(ax, centers[idx], 0.502, centers[idx], 0.453, color=col)

    # Subtle dotted grouping connectors into the Lean 4 verification bar
    for cx in centers:
        arrow(ax, cx, 0.187, cx, 0.151, color='#667788', ls=':', lw=0.85)

    # Cross-pillar dependency arrow from Prop. 7 (V_2^(1,->)=1/3) to Thm. 12 (d=2 paradox)
    arrow(ax, xs[0] + pw + 0.008, 0.530, xs[1] - 0.008, 0.365,
          color='#555555', lw=0.90)

    fig.subplots_adjust(left=0.0, right=1.0, bottom=0.0, top=1.0)
    fig.savefig(os.path.join(HERE, 'discovery_architecture.png'), dpi=300)


if __name__ == '__main__':
    main()
