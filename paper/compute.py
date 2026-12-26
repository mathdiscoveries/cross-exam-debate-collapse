"""Hermetic exact computations for the cross-examination debate collapse paper.

Every mathematical quantity is computed in exact rational arithmetic
(`fractions.Fraction`), with outward-certified decimal bounds for irrational
r-th roots verified via integer power inequalities. Nothing here reads the
manuscript, paper.toml, or claims.toml.
"""

# Standard Library
from decimal import ROUND_CEILING
from decimal import ROUND_FLOOR
from decimal import Decimal
from fractions import Fraction as Fr
from math import comb

# First Party
from ouropen_emit import Emitter

QUANT = Decimal('0.0001')
WITNESS_LINES = 8  # physical lines in the Section 8 Python witness box
BINOM_RMAX = 20
D2_PARADOX_RMAX = 11
LEAKY_NMAX = 13
LEAKY_MMAX = 11
SPINE_TREE_DMAX = 6


def maj_prob(r: int, q: Fr) -> Fr:
    """Exact odd-sample majority probability M_{2r-1}(q) for r >= 1."""
    k = 2 * r - 1
    total = Fr(0)
    one_minus = Fr(1) - q
    for j in range(r, k + 1):
        total += Fr(comb(k, j)) * (q ** j) * (one_minus ** (k - j))
    return total


def c_neq(a: Fr, b: Fr) -> Fr:
    """Disagreement edge catch probability a(1-b) + (1-a)b."""
    return a * (1 - b) + (1 - a) * b


def c_dir(a: Fr, b: Fr) -> Fr:
    """Directed edge catch probability (1-a)b."""
    return (1 - a) * b


def eval_bs(cost, r: int, p: list[Fr], lo: int = 0,
            hi: int | None = None) -> Fr:
    """Exact recursive uniform-sample binary-search catch on [lo, hi]."""
    if hi is None:
        hi = len(p) - 1
    if hi == lo + 1:
        return cost(p[lo], p[hi])
    mid = (lo + hi) // 2
    w = maj_prob(r, p[mid])
    return (w * eval_bs(cost, r, p, lo, mid) +
            (1 - w) * eval_bs(cost, r, p, mid, hi))


def witness() -> Fr:
    """The Section 8 witness box, statement for statement."""
    M = lambda q: 3 * q ** 2 * (1 - q) + q ** 3  # noqa: E731
    p = [Fr(0), Fr(3, 8), Fr(1, 2), Fr(5, 8), Fr(1)]
    c = lambda a, b: (1 - a) * b  # noqa: E731
    L = M(p[1]) * c(p[0], p[1]) + (1 - M(p[1])) * c(p[1], p[2])
    R = M(p[3]) * c(p[2], p[3]) + (1 - M(p[3])) * c(p[3], p[4])
    return M(p[2]) * L + (1 - M(p[2])) * R


def dec(x: Fr, rounding: str) -> Decimal:
    """Exact four-decimal outward rounding via integer floor/ceiling (no double rounding)."""
    scale = 10000
    num = x.numerator * scale
    den = x.denominator
    if rounding == ROUND_FLOOR:
        q = num // den
        assert Fr(q, scale) <= x < Fr(q + 1, scale)
    elif rounding == ROUND_CEILING:
        q = -((-num) // den)
        assert Fr(q - 1, scale) < x <= Fr(q, scale)
    else:
        raise ValueError(f'unsupported rounding mode: {rounding!r}')
    return (Decimal(q) / Decimal(scale)).quantize(QUANT)


def inv_rth_root_dec(base: Fr, r: int, rounding: str) -> Decimal:
    """Certified four-decimal outward bound on base^(-1/r) = (1/base)^(1/r).

    Uses integer bisection on scale 10^4 so the returned Decimal d satisfies
    d^r <= 1/base (for ROUND_FLOOR) or d^r >= 1/base (for ROUND_CEILING),
    checked strictly in exact rational arithmetic.
    """
    target = Fr(1) / base
    scale = 10000
    lo_int = 0
    hi_int = scale * (int(target) + 2)
    while lo_int + 1 < hi_int:
        mid_int = (lo_int + hi_int) // 2
        if Fr(mid_int, scale) ** r <= target:
            lo_int = mid_int
        else:
            hi_int = mid_int
    if rounding == ROUND_FLOOR:
        chosen = hi_int if Fr(hi_int, scale) ** r <= target else lo_int
        assert Fr(chosen, scale) ** r <= target
        assert Fr(chosen + 1, scale) ** r > target
    else:
        chosen = lo_int if Fr(lo_int, scale) ** r >= target else hi_int
        assert Fr(chosen, scale) ** r >= target
        assert chosen == 0 or Fr(chosen - 1, scale) ** r < target
    return (Decimal(chosen) / Decimal(scale)).quantize(QUANT)


def leaky_construct(N: int, M: int) -> tuple[list[Fr], list[list[Fr]]]:
    """Exact three-case M-state leaky-isolation strategy on horizon N."""
    w: list[Fr] = []
    P: list[list[Fr]] = []
    if N >= 2 * M:
        for m in range(M):
            w.append(Fr(1, M))
            row = [Fr(0)] * (N + 1)
            row[2 * m + 1] = Fr(1, 2)
            for i in range(2 * m + 2, N + 1):
                row[i] = Fr(1)
            P.append(row)
    elif M <= N < 2 * M:
        pairs = N - M
        singles = 2 * M - N
        pos = 0
        for _ in range(pairs):
            w.append(Fr(2, N))
            row = [Fr(0)] * (N + 1)
            row[pos + 1] = Fr(1, 2)
            for i in range(pos + 2, N + 1):
                row[i] = Fr(1)
            P.append(row)
            pos += 2
        for _ in range(singles):
            w.append(Fr(1, N))
            row = [Fr(0)] * (N + 1)
            for i in range(pos + 1, N + 1):
                row[i] = Fr(1)
            P.append(row)
            pos += 1
        assert pos == N
    else:
        for pos in range(N):
            w.append(Fr(1, N))
            row = [Fr(0)] * (N + 1)
            for i in range(pos + 1, N + 1):
                row[i] = Fr(1)
            P.append(row)
        for _ in range(M - N):
            w.append(Fr(0))
            row = [Fr(0)] * (N + 1)
            row[N] = Fr(1)
            P.append(row)
    return w, P


def bt_expected_catch_fn(d: int, p_fn, cost) -> Fr:
    """Exact rational Markov propagation of P_BT(d; k=5, T=5d) on sparse nodes.

    Nodes are represented as (depth, pos) pairs matching TreeNode d without
    allocating O(2^d) memory, enabling exact propagation even at d = 32.
    """
    assert d >= 1
    T = 5 * d
    m5_cache: dict[int, Fr] = {}
    local_cache: dict[tuple[int, int], Fr] = {}
    trans_cache: dict[tuple[int, int], list[tuple[tuple[int, int], Fr]]] = {}

    def get_m5(idx: int) -> Fr:
        val = m5_cache.get(idx)
        if val is None:
            val = maj_prob(3, p_fn(idx))
            m5_cache[idx] = val
        return val

    def endpoints(node: tuple[int, int]) -> tuple[int, int]:
        h, pos = node
        width = 1 << (d - h)
        lo = pos * width
        return lo, lo + width

    def get_local(node: tuple[int, int]) -> Fr:
        val = local_cache.get(node)
        if val is not None:
            return val
        h, _ = node
        lo, hi = endpoints(node)
        if h == d:
            val = cost(p_fn(lo), p_fn(hi))
        else:
            mid = (lo + hi) // 2
            val = (cost(p_fn(lo), p_fn(lo + 1)) +
                   cost(p_fn(mid), p_fn(mid + 1)) +
                   cost(p_fn(hi - 1), p_fn(hi))) / 3
        local_cache[node] = val
        return val

    def get_trans(node: tuple[int, int]):
        tr = trans_cache.get(node)
        if tr is not None:
            return tr
        h, pos = node
        lo, hi = endpoints(node)
        p_pass = (Fr(1) - get_m5(lo)) * get_m5(hi)
        p_fail = Fr(1) - p_pass
        parent = (0, 0) if h == 0 else (h - 1, pos // 2)
        out = []
        if h == d:
            if p_pass:
                out.append((node, p_pass))
            if p_fail:
                out.append((parent, p_fail))
        else:
            mid = (lo + hi) // 2
            q = get_m5(mid)
            if p_fail:
                out.append((parent, p_fail))
            if p_pass * q:
                out.append(((h + 1, 2 * pos), p_pass * q))
            if p_pass * (Fr(1) - q):
                out.append(((h + 1, 2 * pos + 1), p_pass * (Fr(1) - q)))
        trans_cache[node] = out
        return out

    dist: dict[tuple[int, int], Fr] = {(0, 0): Fr(1)}
    total_catch = Fr(0)
    for _ in range(T):
        assert sum(dist.values()) == Fr(1)
        for node, mass in dist.items():
            total_catch += mass * get_local(node)
        nxt: dict[tuple[int, int], Fr] = {}
        for node, mass in dist.items():
            for v, pr in get_trans(node):
                nxt[v] = nxt.get(v, Fr(0)) + mass * pr
        dist = {v: m for v, m in nxt.items() if m != 0}
    return total_catch / T


def bt_counterex_fn(d: int):
    """Callable for the non-monotone directed counterexample f_d on {0..2^d}."""
    m = 1 << (d - 1)

    def p_fn(i: int) -> Fr:
        if i < m - 1:
            return Fr(0)
        if i == m - 1:
            return Fr(1)
        if i == m:
            return Fr(1, 2)
        if i == m + 1:
            return Fr(0)
        return Fr(1)

    return p_fn


def const_spine_fn(d: int, x: Fr):
    """Callable for constant-spine prover vector: x on preterminal spine."""
    N = 1 << d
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

    return p_fn


def eval_const_spine_bs(r: int, d: int, x: Fr) -> Fr:
    """Exact disagreement catch of uniform-r binary search on constSpineVec."""
    w = maj_prob(r, x)
    surv = (Fr(1) - w) ** (d - 1)
    return x + (Fr(1, 2) - x) * surv


def main() -> None:
    e = Emitter()

    # 1. Section 8 instant witness box
    wit = witness()
    e.check('witness_exact', wit == Fr(5, 16) + maj_prob(2, Fr(3, 8)) / 16,
            f'got {wit}')
    e.check('witness_below_third', wit < Fr(1, 3))
    e.emit('witness_out', wit, tex=f'{wit.numerator}/{wit.denominator}',
           note='exact Fraction output of Section 8 witness')
    e.emit('witness_lines', WITNESS_LINES,
           note='input_param: physical lines in Section 8 Python witness box')

    # 2. Part I: Binomial identity & algebraic majority tail bound
    binom_checks = 0
    for r in range(1, BINOM_RMAX + 1):
        Cr = comb(2 * r - 1, r)
        for i in range(r):
            lhs = comb(2 * r - 1, r + i) * comb(r + i, r)
            rhs = Cr * comb(r - 1, i)
            e.check(f'binom_id_r{r}_i{i}', lhs == rhs)
            binom_checks += 1
    e.emit('binom_rmax', BINOM_RMAX,
           note='input_param: max r checked for exact binomial tail identity')
    e.emit('binom_checks', binom_checks,
           note='total (r, i) binomial identity checks verified')

    # Exact small-depth k=1 values
    p_d2_dir = [Fr(0), Fr(1, 3), Fr(1, 2), Fr(2, 3), Fr(1)]
    p_d2_neq1 = [Fr(0), Fr(0), Fr(2, 7), Fr(3, 5), Fr(1)]
    p_d2_neq2 = [Fr(0), Fr(2, 5), Fr(5, 7), Fr(1), Fr(1)]
    v1_dir = eval_bs(c_dir, 1, [Fr(0), Fr(1, 2), Fr(1)])
    v1_neq = eval_bs(c_neq, 1, [Fr(0), Fr(1, 2), Fr(1)])
    v2_dir = eval_bs(c_dir, 1, p_d2_dir)
    v2_neq1 = eval_bs(c_neq, 1, p_d2_neq1)
    v2_neq2 = eval_bs(c_neq, 1, p_d2_neq2)
    e.check('v1_exact', v1_dir == Fr(1, 2) and v1_neq == Fr(1, 2))
    e.check('v2_dir_exact', v2_dir == Fr(1, 3))
    e.check('v2_neq_exact', v2_neq1 == Fr(3, 7) and v2_neq2 == Fr(3, 7))
    v2_mid_edge = (Fr(3) + Fr(2, 3) - Fr(2, 9)) / 8
    e.check('v2_mid_gap', v2_mid_edge > Fr(3, 7))
    e.emit('v1_exact', v1_dir, tex=f'{v1_dir.numerator}/{v1_dir.denominator}',
           note='V_1^(1)(0,1) = V_1^(1,->)(0,1)')
    e.emit('v2_dir_exact', v2_dir,
           tex=f'{v2_dir.numerator}/{v2_dir.denominator}',
           note='V_2^(1,->)(0,1)')
    e.emit('v2_neq_exact', v2_neq1,
           tex=f'{v2_neq1.numerator}/{v2_neq1.denominator}',
           note='V_2^(1)(0,1)')
    e.emit('v2_mid_edge', v2_mid_edge, note='middle regime endpoint at q=1/3')
    e.emit('v2_mid_excess', v2_mid_edge - Fr(3, 7), note='31/72 - 3/7')

    # Collapse bounds table across r in {1, 2, 3} and d in {1, 4, 16, 64}
    collapse_rows = []
    for r in (1, 2, 3):
        k = 2 * r - 1
        Cr = comb(k, r)
        cr = Fr(Cr, 2 ** (r - 1))
        r_alpha = cr * Fr(r, r + 1) ** (r + 1)
        e.check(f'r_alpha_ge_clean_r{r}', r_alpha >= Fr(2 ** r, 8 * r))
        for d in (1, 2, 4, 8, 16, 64):
            radon_base = Fr(2 * Cr + (2 * Cr * Cr - Cr) * (d - 1))
            unif_base = Fr((16 ** r) * d)
            spine_base = Fr(2 ** r) + Fr(d - 1) * r_alpha
            clean_base = Fr(2 ** r) * (Fr(1) + Fr(d - 1, 8 * r))
            e.check(f'collapse_order_r{r}_d{d}',
                    clean_base <= spine_base <= radon_base <= unif_base)
            radon_lb = inv_rth_root_dec(radon_base, r, ROUND_FLOOR)
            spine_ub = inv_rth_root_dec(spine_base, r, ROUND_CEILING)
            clean_ub = inv_rth_root_dec(clean_base, r, ROUND_CEILING)
            if d in (1, 4, 16, 64):
                collapse_rows.append(
                    f'${r}$ (${k}$) & ${d}$ & ${radon_lb}$ & '
                    f'${spine_ub}$ & ${clean_ub}$ \\\\'
                )
            if d == 64:
                e.emit(f'radon_lb_r{r}_d64', radon_lb, tex=str(radon_lb),
                       note=f'Radon LB at r={r}, d=64 rounded down')
                e.emit(f'spine_ub_r{r}_d64', spine_ub, tex=str(spine_ub),
                       note=f'Right-spine exact alpha UB at r={r}, d=64 rounded up')
    e.emit_table('collapse_rows', '\n'.join(collapse_rows))

    # Exact k=1 right-spine recurrence checked against full tree
    u = Fr(1, 2)
    qs = []
    for d in range(1, SPINE_TREE_DMAX + 1):
        N = 1 << d
        p = [Fr(0)] * (N + 1)
        p[N] = Fr(1)
        lo = 0
        for qv in reversed(qs):
            mid = (lo + N) // 2
            p[mid] = qv
            lo = mid
        p[N - 1] = Fr(1, 2)
        val_tree = eval_bs(c_neq, 1, p)
        e.check(f'spine_tree_r1_d{d}', val_tree == u)
        q_next = Fr(1, 2) * u
        qs.append(q_next)
        u = q_next * q_next + (1 - q_next) * u
    e.emit('spine_tree_dmax', SPINE_TREE_DMAX,
           note='input_param: max depth checked for exact k=1 spine tree replay')

    # 3. Part II: d=2 uniform non-monotonicity paradox & d=4 depth reversal
    p_paradox = [Fr(0), Fr(3, 8), Fr(1, 2), Fr(5, 8), Fr(1)]
    m3_38 = maj_prob(2, Fr(3, 8))
    e.check('m3_38', m3_38 == 3 * Fr(3, 8) ** 2 * Fr(5, 8) + Fr(3, 8) ** 3)
    e.emit('m3_38', m3_38, note='M_3(3/8)')
    # Single-sample score of the same witness: above 1/3, so the drop below
    # 1/3 at k = 3 is caused by the extra samples, not by the profile alone.
    d2_r1 = eval_bs(c_dir, 1, p_paradox)
    e.check('d2_r1_exact', d2_r1 == Fr(5, 16) + Fr(3, 8) / 16)
    e.check('d2_r1_above_third', d2_r1 > Fr(1, 3))
    e.emit('d2_r1_val', d2_r1, tex=f'{d2_r1.numerator}/{d2_r1.denominator}',
           note='evalBS cDir 1 2 on (0, 3/8, 1/2, 5/8, 1)')
    prev_val = None
    d2_rows = []
    for r in range(2, D2_PARADOX_RMAX + 1):
        val = eval_bs(c_dir, r, p_paradox)
        if r == 2:
            e.check('d2_r2_exact', val == Fr(5, 16) + m3_38 / 16)
            e.emit('d2_r2_val', val, tex=f'{val.numerator}/{val.denominator}',
                   note='evalBS cDir 2 2 on (0, 3/8, 1/2, 5/8, 1)')
            e.emit('d2_r2_gap', Fr(1, 3) - val, note='1/3 - evalBS cDir 2 2')
        else:
            e.check(f'd2_mono_r{r}', val < prev_val and val > Fr(5, 16))
        if r in (2, 3, 4, 5):
            d2_rows.append(
                f'${r}$ (${2*r-1}$) & ${dec(val, ROUND_FLOOR)}$ & '
                f'${dec(val, ROUND_CEILING)}$ \\\\'
            )
        prev_val = val
    e.emit('d2_paradox_rmax', D2_PARADOX_RMAX,
           note='input_param: max r checked in exact Fraction for d=2 paradox')
    e.emit_table('d2_paradox_rows', '\n'.join(d2_rows))

    # d=4 depth reversal 17-entry witness
    p_d4 = [
        Fr(0), Fr(1, 8), Fr(1, 8), Fr(1, 8), Fr(1, 8), Fr(1, 8), Fr(1, 8),
        Fr(1, 4), Fr(1, 4), Fr(3, 8), Fr(1, 2), Fr(1, 2), Fr(5, 8),
        Fr(3, 4), Fr(3, 4), Fr(7, 8), Fr(1),
    ]
    d4_w8 = [eval_bs(c_dir, 1, p_d4, 8 * j, 8 * (j + 1)) for j in range(2)]
    d4_root = eval_bs(c_dir, 1, p_d4)
    e.check('d4_root_decomp',
            d4_root == p_d4[8] * d4_w8[0] + (1 - p_d4[8]) * d4_w8[1])
    e.check('d4_below_quarter', d4_root < Fr(1, 4))
    e.emit('d4_rev_val', d4_root,
           tex=f'{d4_root.numerator}/{d4_root.denominator}',
           note='evalBS cDir 1 4 on 17-entry witness')
    e.emit('d4_rev_gap', Fr(1, 4) - d4_root, note='1/4 - evalBS cDir 1 4 witness')
    e.emit('d4_rev_hi', dec(d4_root, ROUND_CEILING),
           tex=str(dec(d4_root, ROUND_CEILING)),
           note='d=4 reversal witness rounded up to 4 decimals')
    e.emit('d4_left8', d4_w8[0], note='left width-8 subtree score')
    e.emit('d4_right8', d4_w8[1], note='right width-8 subtree score')

    # 4. Part III: Leaky isolation minimax max(1/N, 1/(2M))
    leaky_checked = 0
    for N in range(1, LEAKY_NMAX + 1):
        for M in range(1, LEAKY_MMAX + 1):
            w, P = leaky_construct(N, M)
            e.check(f'leaky_dist_{N}_{M}',
                    len(w) == M and sum(w) == 1 and all(x >= 0 for x in w))
            catches = [
                sum(w[m] * c_neq(P[m][t], P[m][t + 1]) for m in range(M))
                for t in range(N)
            ]
            target = max(Fr(1, N), Fr(1, 2 * M))
            e.check(f'leaky_exact_{N}_{M}', max(catches) == target)
            leaky_checked += 1
    e.emit('leaky_nmax', LEAKY_NMAX,
           note='input_param: max N checked in leaky-isolation tightness sweep')
    e.emit('leaky_mmax', LEAKY_MMAX,
           note='input_param: max M checked in leaky-isolation tightness sweep')
    e.emit('leaky_pairs_checked', leaky_checked,
           note='total (N, M) pairs checked for exact leaky-isolation construction')

    leaky_cases = [
        (4, 1, 'pair-limited'),
        (4, 2, 'boundary'),
        (4, 3, 'mixed'),
        (5, 2, 'pair-limited'),
        (5, 3, 'mixed'),
        (8, 2, 'pair-limited'),
        (8, 4, 'boundary'),
        (8, 5, 'mixed'),
        (4, 6, 'horizon-limited'),
    ]
    leaky_rows = []
    for N, M, regime in leaky_cases:
        target = max(Fr(1, N), Fr(1, 2 * M))
        jf = Fr(1, N)
        pairs = M if N >= 2 * M else (N - M if N >= M else 0)
        singles = 0 if N >= 2 * M else (2 * M - N if N >= M else N)
        leaky_rows.append(
            f'${N}$ & ${M}$ & {regime} & ${pairs}$ / ${singles}$ & '
            f'${target.numerator}/{target.denominator}$ & '
            f'${jf.numerator}/{jf.denominator}$ \\\\'
        )
    e.emit_table('leaky_rows', '\n'.join(leaky_rows))

    # 5. Part IV: Backtracking drift constants & exact rational Markov propagation
    eps5 = maj_prob(3, Fr(1, 4))
    g5 = Fr(1) - eps5
    eta = 2 * (g5 ** 3) - 1
    win_lb = (eta - Fr(1, 5)) / (Fr(1) + eta)
    catch_neq_lb = Fr(1, 7) * Fr(1, 12)
    catch_dir_lb = Fr(1, 7) * Fr(1, 16)
    e.check('bt_eta_gt_2_5', eta > Fr(2, 5))
    e.check('bt_win_gt_1_7', win_lb > Fr(1, 7))
    e.emit('bt_eps5', eps5, note='M_5(1/4)')
    e.emit('bt_g5', g5, note='1 - M_5(1/4)')
    e.emit('bt_eta', eta, note='2*(1 - M_5(1/4))^3 - 1')
    e.emit('bt_eta_num', eta.numerator, note='exact numerator of eta')
    e.emit('bt_eta_den', eta.denominator, note='exact denominator of eta')
    e.emit('bt_eta_margin', 5 * eta.numerator - 2 * eta.denominator,
           note='exact integer numerator excess 5*num(eta) - 2*den(eta)')
    e.emit('bt_eta_lo', dec(eta, ROUND_FLOOR), tex=str(dec(eta, ROUND_FLOOR)),
           note='eta rounded down to 4 decimals')
    e.emit('bt_win_lb_lo', dec(win_lb, ROUND_FLOOR),
           tex=str(dec(win_lb, ROUND_FLOOR)),
           note='(eta - 1/5)/(1 + eta) rounded down to 4 decimals')
    e.emit('bt_catch_neq', catch_neq_lb,
           tex=f'{catch_neq_lb.numerator}/{catch_neq_lb.denominator}',
           note='universal backtracking disagreement lower bound')
    e.emit('bt_catch_dir', catch_dir_lb,
           tex=f'{catch_dir_lb.numerator}/{catch_dir_lb.denominator}',
           note='monotone backtracking directed lower bound')

    # Exact rational Markov propagation on d = 2, 4, 8, 16
    # Compare non-backtracking k=5 on const_spine(d, 1/4) vs P_BT on same vector,
    # and P_BT disagreement vs directed on the non-monotone counterexample f_d.
    bt_rows = []
    for d in (2, 4, 8, 16):
        p_cs_fn = const_spine_fn(d, Fr(1, 4))
        bs_cs = eval_const_spine_bs(3, d, Fr(1, 4))  # k=5 non-backtracking
        bt_cs = bt_expected_catch_fn(d, p_cs_fn, c_neq)
        e.check(f'bt_spine_d{d}_ge_lb', bt_cs >= catch_neq_lb)
        if d >= 3:
            p_ce_fn = bt_counterex_fn(d)
            bt_ce_neq = bt_expected_catch_fn(d, p_ce_fn, c_neq)
            bt_ce_dir = bt_expected_catch_fn(d, p_ce_fn, c_dir)
            ce_ub = Fr(5 * d - 1, 2 * (d - 2) ** 2)
            e.check(f'bt_ce_d{d}_neq_ge_lb', bt_ce_neq >= catch_neq_lb)
            e.check(f'bt_ce_d{d}_dir_le_ub', bt_ce_dir <= ce_ub)
            ce_neq_str = f'${dec(bt_ce_neq, ROUND_FLOOR)}$'
            ce_dir_str = f'${dec(bt_ce_dir, ROUND_CEILING)}$'
            ce_ub_str = f'${dec(ce_ub, ROUND_CEILING)}$'
            if d == 16:
                e.emit('bt_ce_d16_dir_hi', dec(bt_ce_dir, ROUND_CEILING),
                       tex=str(dec(bt_ce_dir, ROUND_CEILING)),
                       note='exact directed catch of f_16 at d=16 rounded up')
                e.emit('bt_ce_d16_neq_lo', dec(bt_ce_neq, ROUND_FLOOR),
                       tex=str(dec(bt_ce_neq, ROUND_FLOOR)),
                       note='exact disagreement catch of f_16 at d=16 rounded down')
                e.emit('bt_cs_d16_bs_hi', dec(bs_cs, ROUND_CEILING),
                       tex=str(dec(bs_cs, ROUND_CEILING)),
                       note='k=5 non-backtracking on const_spine(16, 1/4) rounded up')
                e.emit('bt_cs_d16_bt_lo', dec(bt_cs, ROUND_FLOOR),
                       tex=str(dec(bt_cs, ROUND_FLOOR)),
                       note='P_BT on const_spine(16, 1/4) rounded down')
        else:
            ce_neq_str = '---'
            ce_dir_str = '---'
            ce_ub_str = '---'
        bt_rows.append(
            f'${d}$ & ${dec(bs_cs, ROUND_CEILING)}$ & '
            f'${dec(bt_cs, ROUND_FLOOR)}$ & {ce_neq_str} & '
            f'{ce_dir_str} & {ce_ub_str} \\\\'
        )
    e.emit_table('bt_markov_rows', '\n'.join(bt_rows))

    # Exact counterexample at d = 3
    ce3_dir = bt_expected_catch_fn(3, bt_counterex_fn(3), c_dir)
    e.check('bt_ce_d3_le_ub', ce3_dir <= Fr(5 * 3 - 1, 2 * (3 - 2) ** 2))
    e.emit('bt_ce_d3_dir', ce3_dir, note='exact directed catch of f_3 at d=3')

    # Exhaustive ternary grid {0, 1/2, 1} for d = 1, 2, 3
    ternary_vals = [Fr(0), Fr(1, 2), Fr(1)]
    total_ternary = 0
    for d in (1, 2, 3):
        m_int = (1 << d) - 1
        min_c = Fr(2)
        count = 3 ** m_int
        for idx in range(count):
            tmp = idx
            p = [Fr(0)] + [Fr(0)] * m_int + [Fr(1)]
            for j in range(m_int):
                p[j + 1] = ternary_vals[tmp % 3]
                tmp //= 3
            val = bt_expected_catch_fn(d, p.__getitem__, c_neq)
            if val < min_c:
                min_c = val
            assert val >= catch_neq_lb
            total_ternary += 1
        e.check(f'ternary_d{d}_min_ge_lb', min_c >= catch_neq_lb)
        e.emit(f'ternary_min_d{d}', min_c,
               note=f'exact minimum btExpectedCatch cNeq on {{0,1/2,1}} grid at d={d}')
    e.emit('ternary_total', total_ternary,
           note='total ternary prover vectors exhaustively checked for d=1,2,3')

    e.save()


if __name__ == '__main__':
    main()
