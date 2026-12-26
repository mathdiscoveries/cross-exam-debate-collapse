"""Page-1 hero figure: collapse vs. backtracking recovery and d=2 non-monotonicity.

Standalone: recomputes every plotted curve directly from exact rational formulas.
Writes hero.png (6.51 in x 1.60 in at 300 DPI) next to this script.
"""

# Standard Library
import math
import os
from fractions import Fraction as Fr

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
plt.rcParams.update({
    'font.size': 8,
    'font.family': 'serif',
    'mathtext.fontset': 'cm',
})


def maj_prob(r: int, q: Fr) -> Fr:
    k = 2 * r - 1
    return sum(
        Fr(math.comb(k, j)) * (q ** j) * ((1 - q) ** (k - j))
        for j in range(r, k + 1)
    )


# Proposition 13 depth-reversal witness on [0, 16], coordinates in eighths.
D4_WITNESS = [Fr(n, 8) for n in
              (0, 1, 1, 1, 1, 1, 1, 2, 2, 3, 4, 4, 5, 6, 6, 7, 8)]


def eval_bs_dir(r: int, p: list[Fr]) -> Fr:
    """Exact directed binary-search catch evalBS(c_dir, r, d, 0, p)."""

    def go(lo: int, width: int) -> Fr:
        if width == 1:
            return (1 - p[lo]) * p[lo + 1]
        half = width // 2
        w = maj_prob(r, p[lo + half])
        return w * go(lo, half) + (1 - w) * go(lo + half, half)

    return go(0, len(p) - 1)


def bt_const_spine_catch(d: int, x: Fr) -> float:
    """Exact rational Markov evaluation of P_BT(d; k=5, T=5d) on constSpine(x)."""
    N = 1 << d
    T = 5 * d
    spine_pts = set()
    lo = 0
    for _ in range(d - 1):
        mid = (lo + N) // 2
        spine_pts.add(mid)
        lo = mid

    def p_fn(i: int) -> Fr:
        if i == N:
            return Fr(1)
        if i == N - 1:
            return Fr(1, 2)
        if i in spine_pts:
            return x
        return Fr(0)

    m5_cache: dict[int, Fr] = {}

    def get_m5(i: int) -> Fr:
        if i not in m5_cache:
            m5_cache[i] = maj_prob(3, p_fn(i))
        return m5_cache[i]

    def c_neq(a: Fr, b: Fr) -> Fr:
        return a * (1 - b) + (1 - a) * b

    dist: dict[tuple[int, int], Fr] = {(0, 0): Fr(1)}
    total = Fr(0)
    for _ in range(T):
        nxt: dict[tuple[int, int], Fr] = {}
        for (h, pos), mass in dist.items():
            width = 1 << (d - h)
            lo_n = pos * width
            hi_n = lo_n + width
            if h == d:
                loc = c_neq(p_fn(lo_n), p_fn(hi_n))
            else:
                mid_n = (lo_n + hi_n) // 2
                loc = (c_neq(p_fn(lo_n), p_fn(lo_n + 1)) +
                       c_neq(p_fn(mid_n), p_fn(mid_n + 1)) +
                       c_neq(p_fn(hi_n - 1), p_fn(hi_n))) / 3
            total += mass * loc
            p_pass = (Fr(1) - get_m5(lo_n)) * get_m5(hi_n)
            p_fail = Fr(1) - p_pass
            parent = (0, 0) if h == 0 else (h - 1, pos // 2)
            if h == d:
                if p_pass:
                    nxt[(h, pos)] = nxt.get((h, pos), Fr(0)) + mass * p_pass
                if p_fail:
                    nxt[parent] = nxt.get(parent, Fr(0)) + mass * p_fail
            else:
                mid_n = (lo_n + hi_n) // 2
                q = get_m5(mid_n)
                if p_fail:
                    nxt[parent] = nxt.get(parent, Fr(0)) + mass * p_fail
                if p_pass * q:
                    lc = (h + 1, 2 * pos)
                    nxt[lc] = nxt.get(lc, Fr(0)) + mass * p_pass * q
                if p_pass * (Fr(1) - q):
                    rc = (h + 1, 2 * pos + 1)
                    nxt[rc] = nxt.get(rc, Fr(0)) + mass * p_pass * (Fr(1) - q)
        dist = {k_n: v for k_n, v in nxt.items() if v != 0}
    return float(total / T)


def main() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.51, 1.60))

    # Left panel: Non-backtracking collapse vs. flat backtracking recovery
    ds = [1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64]
    colors = {1: '#1f4e79', 2: '#2e7d6f', 3: '#b9770e'}
    end_y = {}
    for r in (1, 2, 3):
        k = 2 * r - 1
        Cr = math.comb(k, r)
        cr = Cr / (2 ** (r - 1))
        r_alpha = cr * ((r / (r + 1)) ** (r + 1))
        ub = [(2 ** r + (d - 1) * r_alpha) ** (-1.0 / r) for d in ds]
        ax1.semilogx(ds, ub, '-', color=colors[r], lw=1.25)
        end_y[r] = ub[-1]
    ax1.text(68.0, end_y[3], r'$r=3$ ($k=5$) UB', ha='left', va='center',
             fontsize=6.4, color=colors[3])
    ax1.text(68.0, end_y[2], r'$r=2$ ($k=3$) UB', ha='left', va='center',
             fontsize=6.4, color=colors[2])
    ax1.text(68.0, end_y[1] + 0.012, r'$r=1$ ($k=1$) UB', ha='left', va='center',
             fontsize=6.4, color=colors[1])

    # Radon LB for r=1
    lb_r1 = [1.0 / (d + 1) for d in ds]
    ax1.semilogx(ds, lb_r1, ':', color='#1f4e79', lw=1.1)
    ax1.text(1.08, 0.145, r'Radon LB ($r=1$)', ha='left', va='center',
             fontsize=6.4, color='#1f4e79')

    # Backtracking on constant spine x=1/4 and universal floor 1/84
    ds_bt = [1, 2, 4, 8, 16, 32]
    ys_bt = [bt_const_spine_catch(d, Fr(1, 4)) for d in ds_bt]
    ax1.semilogx(ds_bt, ys_bt, 'o-', color='#b03a2e', ms=2.8, lw=1.15)
    ax1.text(28.0, ys_bt[-1] + 0.032, r'$P_{\mathrm{BT}}$ ($c_{\neq}$) on $x=1/4$ spine',
             ha='center', va='bottom', fontsize=6.5, color='#b03a2e')
    ax1.axhline(1.0 / 84.0, color='#b03a2e', lw=0.9, ls='--')
    ax1.text(1.08, 1.0 / 84.0 + 0.018, r'$P_{\mathrm{BT}}$ $c_{\neq}$ LB $1/84$, all $p$',
             ha='left', va='bottom', fontsize=6.5, color='#b03a2e')

    ax1.set_xticks([1, 2, 4, 8, 16, 32, 64])
    ax1.set_xticklabels(['1', '2', '4', '8', '16', '32', '64'])
    ax1.set_xlim(0.9, 250)
    ax1.set_ylim(-0.01, 0.56)
    ax1.set_xlabel(r'depth $d=\log_2 N$ (log scale)', labelpad=1.5)
    ax1.set_ylabel(r'catch probability', labelpad=1.5)
    ax1.set_title(r'Thm. 8 collapse UBs vs. $P_{\mathrm{BT}}$',
                  fontsize=8.2, pad=3)

    # Right panel: d=2 directed non-monotonicity & d=4 reversal
    rs = list(range(2, 9))
    ks = [2 * r - 1 for r in rs]
    x0 = Fr(3, 8)
    f_exact = [Fr(5, 16) + maj_prob(r, x0) / 16 for r in rs]
    f_vals = [float(v) for v in f_exact]
    d4_exact = eval_bs_dir(1, D4_WITNESS)
    gap_d2 = Fr(1, 3) - f_exact[0]
    gap_d4 = Fr(1, 4) - d4_exact
    third, quarter = 1.0 / 3.0, 0.25

    ax2.axhline(third, color='#1f4e79', lw=0.9, ls='--')
    ax2.text(15.5, third + 0.003, r'$V_2^{(1),\to}=1/3$', ha='right',
             va='bottom', fontsize=6.8, color='#1f4e79')
    ax2.axhline(quarter, color='0.45', lw=0.9, ls='--')
    ax2.text(15.5, quarter - 0.005, r'$V_d^{(\infty),\to}=1/4$',
             ha='right', va='top', fontsize=6.8, color='0.35')

    ax2.plot([1], [third], 's', color='#1f4e79', ms=4.4, zorder=4)
    ax2.text(1.7, third + 0.006, r'$d=2,k=1$', ha='center', va='bottom',
             fontsize=6.2, color='#1f4e79')
    ax2.plot(ks, f_vals, 'o-', color='#b03a2e', ms=3.2, lw=1.2, zorder=4)
    ax2.text(7.7, third + 0.006,
             r'$d=2$ witness UB $F_{(k+1)/2}(3/8)$', ha='center',
             va='bottom', fontsize=6.2, color='#b03a2e')
    ax2.plot([1], [float(d4_exact)], 'D', color='#2e7d6f', ms=4.4,
             zorder=5)
    ax2.text(1.7, quarter + 0.011, r'$d=4,k=1$', ha='center',
             va='bottom', fontsize=6.2, color='#2e7d6f')

    # Exact-gap zooms: both separations are ~1e-3, invisible at full scale.
    span = 0.0017
    zooms = (
        (0.225, third, float(f_exact[0]), 'o', '#b03a2e', '#1f4e79',
         r'$k=3$: $1361/4096$', r'$-13/12288$', gap_d2),
        (0.625, quarter, float(d4_exact), 'D', '#2e7d6f', '0.45',
         r'$k=1$: $32657/131072$', r'$-111/131072$', gap_d4),
    )
    for x_ax, level, val, mk, col, lcol, ttl, glabel, gap in zooms:
        assert glabel.strip('$-') == f'{gap.numerator}/{gap.denominator}'
        ins = ax2.inset_axes([x_ax, 0.278, 0.375, 0.268])
        ins.axhline(level, color=lcol, lw=1.0, ls='--')
        ins.plot([0.0], [val], mk, color=col, ms=4.2, zorder=4)
        ins.annotate('', xy=(0.0, val), xytext=(0.0, level),
                     arrowprops=dict(arrowstyle='<->', mutation_scale=6.0,
                                     color='0.1', lw=0.75,
                                     shrinkA=0.5, shrinkB=2.4))
        ins.text(0.11, (val + level) / 2, glabel, ha='left',
                 va='center', fontsize=7.0, color='0.05')
        ins.set_xlim(-0.28, 1.05)
        ins.set_ylim(level - 0.79 * span, level + 0.21 * span)
        ins.set_xticks([])
        ins.set_yticks([])
        ins.set_title(ttl, fontsize=6.7, pad=2.0, color=col)
        for sp in ins.spines.values():
            sp.set_linewidth(0.65)
            sp.set_color('0.45')
    ax2.text(0.43, 0.135, 'insets: same vertical zoom', fontsize=6.0,
             color='0.35', ha='center', va='center', transform=ax2.transAxes)

    ax2.set_xticks([1, 3, 5, 7, 9, 11, 13, 15])
    ax2.set_xlim(0.2, 15.8)
    ax2.set_ylim(0.214, 0.366)
    ax2.set_xlabel(r'odd samples per midpoint $k=2r-1$', labelpad=1.5)
    ax2.set_ylabel(r'directed catch', labelpad=1.5)
    ax2.set_title(r'witness UBs: $d=2$ paradox & $d=4$ reversal',
                  fontsize=8.2, pad=3)

    for ax in (ax1, ax2):
        ax.spines['top'].set_visible(False)
        ax.spines['right'].set_visible(False)
        ax.tick_params(labelsize=7.2)

    fig.subplots_adjust(left=0.075, right=0.99, bottom=0.22, top=0.86,
                        wspace=0.27)
    fig.savefig(os.path.join(HERE, 'hero.png'), dpi=300)


if __name__ == '__main__':
    main()
