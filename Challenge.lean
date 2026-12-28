/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Palomar Challenge: Exact Collapse, Non-Monotonicity, Leaky Isolation, and Backtracking Recovery in Cross-Examination Debate

Definitions verbatim as in `CrossExamDebateCollapse/Defs.lean`; 15 compared theorems
matched by `Solution.lean` via `comparator.json`.
-/

@[expose] public section

namespace CrossExamDebateCollapse

/-- Probability that at least `r` out of `2 * r - 1` independent `Bernoulli(q)` trials
return `1` (the odd-sample majority probability `M_{2r-1}(q)` for `r ≥ 1`).
Both subtractions are taken in `ℕ` and are exact for `r ≥ 1`: then `1 ≤ 2 * r`, and every
index `j` of the sum satisfies `j ≤ 2 * r - 1`. At `r = 0` the difference `2 * r - 1` truncates
to `0` and the sum equals `1`; no compared theorem makes a claim about that value. -/
def majProb (r : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc r (2 * r - 1),
    (Nat.choose (2 * r - 1) j : ℝ) * q ^ j * (1 - q) ^ (2 * r - 1 - j)

/-- Disagreement catch probability on an adjacent edge `(t, t+1)` with false-answer
probabilities `a, b`: `c_neq(a, b) = a * (1 - b) + (1 - a) * b`. -/
def cNeq (a b : ℝ) : ℝ :=
  a * (1 - b) + (1 - a) * b

/-- Directed catch probability on an adjacent edge `(t, t+1)` with false-answer
probabilities `a, b`: `c_dir(a, b) = (1 - a) * b`. -/
def cDir (a b : ℝ) : ℝ :=
  (1 - a) * b

/-- A valid stateless randomized prover vector on `{0, ..., N}` with endpoints `a, b`:
all entries `p i` for `i ≤ N` lie in `[0, 1]`, with `p 0 = a` and `p N = b`. -/
def IsProverVec (N : ℕ) (a b : ℝ) (p : ℕ → ℝ) : Prop :=
  (∀ i ≤ N, 0 ≤ p i ∧ p i ≤ 1) ∧ p 0 = a ∧ p N = b

/-- Recursive uniform-sample binary-search expected catch probability on the dyadic interval
`[lo, lo + 2^d]` using `k = 2 * r - 1` fresh samples at every midpoint. -/
def evalBS (cost : ℝ → ℝ → ℝ) (r : ℕ) : ℕ → ℕ → (ℕ → ℝ) → ℝ
  | 0, lo, p => cost (p lo) (p (lo + 1))
  | d + 1, lo, p =>
    let m := lo + 2 ^ d
    let w := majProb r (p m)
    w * evalBS cost r d lo p + (1 - w) * evalBS cost r d m p

/-- Recursive binary-search expected catch probability on `[lo, lo + 2^d]` under an arbitrary
depth-indexed odd sample-size schedule `rSched`, taking `k_j = 2 * rSched j - 1` fresh samples
at depth `j` below the root (`lvl` tracks the current depth from the root). -/
def evalBSSched (cost : ℝ → ℝ → ℝ) (rSched : ℕ → ℕ) : ℕ → ℕ → ℕ → (ℕ → ℝ) → ℝ
  | 0, _, lo, p => cost (p lo) (p (lo + 1))
  | d + 1, lvl, lo, p =>
    let m := lo + 2 ^ d
    let w := majProb (rSched lvl) (p m)
    w * evalBSSched cost rSched d (lvl + 1) lo p +
      (1 - w) * evalBSSched cost rSched d (lvl + 1) m p

/-- Minimax catch probability `V_d^{(2r-1), cost}(a, b)` of uniform-sample binary search
over all valid stateless prover vectors `p` on `{0, ..., 2^d}` with `p 0 = a, p (2^d) = b`. -/
noncomputable def minimaxBS (cost : ℝ → ℝ → ℝ) (r d : ℕ) (a b : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ p : ℕ → ℝ, IsProverVec (2 ^ d) a b p ∧ v = evalBS cost r d 0 p}

/-- Exact-threshold binary-search expected catch probability on `[lo, lo + 2^d]` with
arbitrary node-dependent tie-breaking probability `tie d lo ∈ [0, 1]` at `p m = 1/2`:
goes left when `p m > 1/2` and right when `p m < 1/2`. -/
noncomputable def evalBSThresh (cost : ℝ → ℝ → ℝ) (tie : ℕ → ℕ → ℝ) :
    ℕ → ℕ → (ℕ → ℝ) → ℝ
  | 0, lo, p => cost (p lo) (p (lo + 1))
  | d + 1, lo, p =>
    let m := lo + 2 ^ d
    let w := if p m > 1 / 2 then 1 else if p m < 1 / 2 then 0 else tie d lo
    w * evalBSThresh cost tie d lo p + (1 - w) * evalBSThresh cost tie d m p

/-- Infimal catch probability `V_d^{(∞), cost}(a, b)` of exact-threshold binary search
with tie-breaking rule `tie`. -/
noncomputable def minimaxBSThresh (cost : ℝ → ℝ → ℝ) (tie : ℕ → ℕ → ℝ)
    (d : ℕ) (a b : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ p : ℕ → ℝ, IsProverVec (2 ^ d) a b p ∧ v = evalBSThresh cost tie d 0 p}

/-- A probability distribution on a finite type `α`: nonnegative weights summing to `1`. -/
def IsFiniteDist {α : Type} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- Pushforward of a distribution `μ` on `α` along `f : α → β`, evaluated at `σ : β`. -/
def pushforward {α β : Type} [Fintype α] [DecidableEq β]
    (f : α → β) (μ : α → ℝ) (σ : β) : ℝ :=
  ∑ x : α, if f x = σ then μ x else 0

/-- A finite-alphabet deterministic transition system of horizon `N`:
finite alphabets `Alphabet t` for `t ∈ {0, ..., N}`, arbitrary deterministic transition
maps `step t : Alphabet t → Alphabet (t + 1)`, and a reference trajectory `trueState`
satisfying `step t (trueState t) = trueState (t + 1)`. The instances
`TransitionSystem.instFintypeAlphabet` and `TransitionSystem.instDecidableEqAlphabet` below
pass its fields `fintypeAlphabet` and `decEqAlphabet` to instance search and add no condition. -/
structure TransitionSystem (N : ℕ) where
  Alphabet : Fin (N + 1) → Type
  [fintypeAlphabet : ∀ t, Fintype (Alphabet t)]
  [decEqAlphabet : ∀ t, DecidableEq (Alphabet t)]
  step : ∀ t : Fin N, Alphabet t.castSucc → Alphabet t.succ
  trueState : ∀ t : Fin (N + 1), Alphabet t
  step_trueState : ∀ t : Fin N, step t (trueState t.castSucc) = trueState t.succ

instance TransitionSystem.instFintypeAlphabet {N : ℕ} (sys : TransitionSystem N)
    (t : Fin (N + 1)) : Fintype (sys.Alphabet t) :=
  sys.fintypeAlphabet t

instance TransitionSystem.instDecidableEqAlphabet {N : ℕ} (sys : TransitionSystem N)
    (t : Fin (N + 1)) : DecidableEq (sys.Alphabet t) :=
  sys.decEqAlphabet t

/-- An `M`-state leaky-isolation strategy for a transition system `sys`:
a prior `weight` on `Fin M` and conditional marginal distributions `marginal m t` on
`sys.Alphabet t`, satisfying honest start (`marginal m 0 (trueState 0) = 1`) and
false end (`marginal m N (trueState N) = 0`) for every hidden state `m`. -/
structure LeakyStrategy {N : ℕ} (sys : TransitionSystem N) (M : ℕ) where
  weight : Fin M → ℝ
  weight_dist : IsFiniteDist weight
  marginal : Fin M → ∀ t : Fin (N + 1), sys.Alphabet t → ℝ
  marginal_dist : ∀ m t, IsFiniteDist (marginal m t)
  honest_start : ∀ m, marginal m 0 (sys.trueState 0) = 1
  false_end : ∀ m, marginal m (Fin.last N) (sys.trueState (Fin.last N)) = 0

/-- Expected Judge catch probability `c_t(D)` on edge `(t, t + 1)` under an `M`-state
leaky-isolation strategy `D`: the Judge draws hidden state `m ~ D.weight` and independent
symbols `Y_1 ~ D.marginal m t`, `Y_2 ~ D.marginal m (t + 1)`, catching `D` iff
`Y_2 ≠ sys.step t Y_1`. -/
def leakyEdgeCatch {N M : ℕ} {sys : TransitionSystem N}
    (D : LeakyStrategy sys M) (t : Fin N) : ℝ :=
  ∑ m : Fin M, D.weight m *
    (1 - ∑ σ : sys.Alphabet t.succ,
      pushforward (sys.step t) (D.marginal m t.castSucc) σ *
        D.marginal m t.succ σ)

/-- A node in the full binary tree `T_d` of dyadic subintervals of `[0, 2^d]` (having
`2^(d+1) - 1` nodes total): `depth ∈ {0, ..., d}` is the distance from the root, and
`pos ∈ {0, ..., 2^depth - 1}` is the left-to-right index at that depth. The instance
`TreeNode.instFintype` below enumerates the nodes through their bijection with the pairs of a
depth `h : Fin (d + 1)` and a position in `Fin (2 ^ h)`, so a sum over `TreeNode d` takes every
node once. -/
@[ext]
structure TreeNode (d : ℕ) where
  depth : Fin (d + 1)
  pos : Fin (2 ^ depth.val)
  deriving DecidableEq

instance TreeNode.instFintype (d : ℕ) : Fintype (TreeNode d) :=
  Fintype.ofEquiv ((h : Fin (d + 1)) × Fin (2 ^ h.val))
    { toFun := fun s => ⟨s.1, s.2⟩
      invFun := fun u => ⟨u.depth, u.pos⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The root node `[0, 2^d]` of `TreeNode d`. -/
def TreeNode.root (d : ℕ) : TreeNode d :=
  ⟨⟨0, Nat.zero_lt_succ d⟩, ⟨0, Nat.zero_lt_one⟩⟩

/-- Left endpoint `lo = pos * 2^(d - depth)` of the dyadic interval represented by `u`. -/
def TreeNode.lo {d : ℕ} (u : TreeNode d) : ℕ :=
  u.pos.val * 2 ^ (d - u.depth.val)

/-- Right endpoint `hi = (pos + 1) * 2^(d - depth)` of the dyadic interval represented by `u`. -/
def TreeNode.hi {d : ℕ} (u : TreeNode d) : ℕ :=
  (u.pos.val + 1) * 2 ^ (d - u.depth.val)

/-- Midpoint `mid = (2 * pos + 1) * 2^(d - (depth + 1))` of an internal node `u`. -/
def TreeNode.mid {d : ℕ} (u : TreeNode d) : ℕ :=
  (2 * u.pos.val + 1) * 2 ^ (d - (u.depth.val + 1))

/-- Parent of `u` in `TreeNode d` (the root maps to itself). -/
def TreeNode.parent {d : ℕ} (u : TreeNode d) : TreeNode d :=
  if h : u.depth.val = 0 then
    u
  else
    ⟨⟨u.depth.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le u.depth.val 1) u.depth.isLt⟩,
     ⟨u.pos.val / 2,
      Nat.div_lt_of_lt_mul
        (Nat.lt_of_lt_of_eq u.pos.isLt
          (Eq.trans
            (congrArg (2 ^ ·) (Nat.sub_add_cancel (Nat.pos_of_ne_zero h)).symm)
            (Eq.trans (Nat.pow_succ 2 (u.depth.val - 1))
              (Nat.mul_comm (2 ^ (u.depth.val - 1)) 2))))⟩⟩

/-- Left child `[lo, mid]` of an internal node `u` (`u.depth.val < d`). -/
def TreeNode.leftChild {d : ℕ} (u : TreeNode d) (h : u.depth.val < d) : TreeNode d :=
  ⟨⟨u.depth.val + 1, Nat.succ_lt_succ h⟩,
   ⟨2 * u.pos.val,
    Nat.lt_of_lt_of_eq
      (Nat.mul_lt_mul_of_pos_left u.pos.isLt Nat.zero_lt_two)
      (Eq.trans (Nat.mul_comm 2 (2 ^ u.depth.val)) (Nat.pow_succ 2 u.depth.val).symm)⟩⟩

/-- Right child `[mid, hi]` of an internal node `u` (`u.depth.val < d`). -/
def TreeNode.rightChild {d : ℕ} (u : TreeNode d) (h : u.depth.val < d) : TreeNode d :=
  ⟨⟨u.depth.val + 1, Nat.succ_lt_succ h⟩,
   ⟨2 * u.pos.val + 1,
    Nat.lt_of_lt_of_eq
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * u.pos.val + 1))
        (Nat.le_trans (Nat.le_of_eq (Nat.mul_succ 2 u.pos.val).symm)
          (Nat.mul_le_mul_left 2 u.pos.isLt)))
      (Eq.trans (Nat.mul_comm 2 (2 ^ u.depth.val)) (Nat.pow_succ 2 u.depth.val).symm)⟩⟩

/-- One-step Markov transition probability from node `u` to node `v` under the backtracking
cross-examination protocol `P_BT(d; k=5, T=5d)`. Endpoint verification takes `k = 5` fresh
samples at `u.lo` and `5` at `u.hi`, passing with probability
`(1 - majProb 3 (p u.lo)) * majProb 3 (p u.hi)`. On failure the walk moves to `u.parent`;
on pass a leaf stays at `u`, while an internal node takes `5` fresh samples at `u.mid` and
descends to `leftChild` (if majority `1`) or `rightChild` (if majority `0`). -/
noncomputable def btTrans (d : ℕ) (p : ℕ → ℝ) (u v : TreeNode d) : ℝ :=
  let pass := (1 - majProb 3 (p u.lo)) * majProb 3 (p u.hi)
  if h : u.depth.val < d then
    let q := majProb 3 (p u.mid)
    (if v = u.parent then 1 - pass else 0) +
      (if v = u.leftChild h then pass * q else 0) +
      (if v = u.rightChild h then pass * (1 - q) else 0)
  else
    (if v = u then pass else 0) + (if v = u.parent then 1 - pass else 0)

/-- Distribution over `TreeNode d` after `t` transitions of `P_BT(d; k=5, T=5d)` starting
at `TreeNode.root d`. -/
noncomputable def btDist (d : ℕ) (p : ℕ → ℝ) : ℕ → TreeNode d → ℝ
  | 0, v => if v = TreeNode.root d then 1 else 0
  | t + 1, v => ∑ u : TreeNode d, btDist d p t u * btTrans d p u v

/-- Expected Judge catch probability when `P_BT` stops at node `u`: a leaf nominates its
unique edge `(u.lo, u.lo + 1)`, while an internal node chooses uniformly among the three
edge slots `(u.lo, u.lo + 1)`, `(u.mid, u.mid + 1)`, and `(u.hi - 1, u.hi)`. -/
noncomputable def btLocalCatch (cost : ℝ → ℝ → ℝ) {d : ℕ} (p : ℕ → ℝ) (u : TreeNode d) : ℝ :=
  if u.depth.val < d then
    (cost (p u.lo) (p (u.lo + 1)) +
      cost (p u.mid) (p (u.mid + 1)) +
      cost (p (u.hi - 1)) (p u.hi)) / 3
  else
    cost (p u.lo) (p (u.lo + 1))

/-- Overall expected Judge catch probability of `P_BT(d; k=5, T=5d)` with independent
uniform stopping time `τ ∈ {0, ..., 5d - 1}`. -/
noncomputable def btExpectedCatch (cost : ℝ → ℝ → ℝ) (d : ℕ) (p : ℕ → ℝ) : ℝ :=
  (∑ t ∈ Finset.range (5 * d),
    ∑ u : TreeNode d, btDist d p t u * btLocalCatch cost p u) / (5 * d : ℝ)

/-- Number of prover queries made during a single backtracking transition from node `u`:
`5` queries at `u.lo` and `5` at `u.hi`, plus `5` additional queries at `u.mid` when `u`
is internal and the endpoint verification passes (`passEndpoints = true`). -/
def btStepQueries {d : ℕ} (u : TreeNode d) (passEndpoints : Bool) : ℕ :=
  5 + 5 + if u.depth.val < d ∧ passEndpoints then 5 else 0

/-! ### Compared Theorems (15 theorems, 100% Max Compared Lean) -/

/-- **Theorem 2.1(1) (Algebraic Majority Tail Bound)**: For every `r ≥ 1` and `q ∈ [0, 1]`,
`majProb r q ≤ choose(2r - 1, r) * q^r` and `1 - majProb r q ≤ choose(2r - 1, r) * (1 - q)^r`. -/
theorem majProb_le_choose_mul_pow {r : ℕ} (hr : 1 ≤ r) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    majProb r q ≤ (Nat.choose (2 * r - 1) r : ℝ) * q ^ r ∧
      1 - majProb r q ≤ (Nat.choose (2 * r - 1) r : ℝ) * (1 - q) ^ r := by
  sorry

/-- **Theorem 2.1(2) (Bellman Radon Lower Bound)**: For every `r ≥ 1`, `d ≥ 1`,
`a ∈ [0, 1)`, `b ∈ (0, 1]`, and valid prover vector `p` on `{0, ..., 2^d}` with endpoints
`a, b`, the directed and disagreement binary-search catch probabilities satisfy the exact
Bellman Radon lower bound; at `(0, 1)`, `minimaxBS` is at least `(1 / 16) * d^(-1/r)`. -/
theorem evalBS_radon_lower_bound {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b ≤ 1)
    {p : ℕ → ℝ} (hp : IsProverVec (2 ^ d) a b p) :
    ((Nat.choose (2 * r - 1) r : ℝ) * ((1 - a) ^ (-(r : ℝ)) + b ^ (-(r : ℝ))) +
        (2 * (Nat.choose (2 * r - 1) r : ℝ) ^ 2 - (Nat.choose (2 * r - 1) r : ℝ)) *
          ((d : ℝ) - 1)) ^ (-(1 / (r : ℝ))) ≤ evalBS cDir r d 0 p ∧
    evalBS cDir r d 0 p ≤ evalBS cNeq r d 0 p ∧
    ((1 / 16 : ℝ) * (d : ℝ) ^ (-(1 / (r : ℝ))) ≤
      (2 * (Nat.choose (2 * r - 1) r : ℝ) +
        (2 * (Nat.choose (2 * r - 1) r : ℝ) ^ 2 - (Nat.choose (2 * r - 1) r : ℝ)) *
          ((d : ℝ) - 1)) ^ (-(1 / (r : ℝ))) ∧
     (2 * (Nat.choose (2 * r - 1) r : ℝ) +
        (2 * (Nat.choose (2 * r - 1) r : ℝ) ^ 2 - (Nat.choose (2 * r - 1) r : ℝ)) *
          ((d : ℝ) - 1)) ^ (-(1 / (r : ℝ))) ≤ minimaxBS cDir r d 0 1 ∧
     minimaxBS cDir r d 0 1 ≤ minimaxBS cNeq r d 0 1) := by
  sorry

/-- **Theorem 2.1(3) (Exact Small-Depth Minimax Values for `k = 1`)**:
- `V_1^{(1),→}(0, 1) = V_1^{(1)}(0, 1) = 1 / 2`;
- `V_2^{(1),→}(0, 1) = 1 / 3` (attained at `(0, 1/3, 1/2, 2/3, 1)`);
- `V_2^{(1)}(0, 1) = 3 / 7` over all unrestricted `(p_1, p_2, p_3) ∈ [0, 1]^3`, uniquely attained
  at `(0, 0, 2/7, 3/5, 1)` and `(0, 2/5, 5/7, 1, 1)`. -/
theorem exact_small_depth_values :
    minimaxBS cDir 1 1 0 1 = 1 / 2 ∧
    minimaxBS cNeq 1 1 0 1 = 1 / 2 ∧
    minimaxBS cDir 1 2 0 1 = 1 / 3 ∧
    minimaxBS cNeq 1 2 0 1 = 3 / 7 ∧
    (∃ p : ℕ → ℝ, IsProverVec 4 0 1 p ∧ evalBS cDir 1 2 0 p = 1 / 3 ∧
      p 1 = 1 / 3 ∧ p 2 = 1 / 2 ∧ p 3 = 2 / 3) ∧
    (∃ p₁ p₂ : ℕ → ℝ,
      IsProverVec 4 0 1 p₁ ∧ IsProverVec 4 0 1 p₂ ∧
      evalBS cNeq 1 2 0 p₁ = 3 / 7 ∧ evalBS cNeq 1 2 0 p₂ = 3 / 7 ∧
      p₁ 1 = 0 ∧ p₁ 2 = 2 / 7 ∧ p₁ 3 = 3 / 5 ∧
      p₂ 1 = 2 / 5 ∧ p₂ 2 = 5 / 7 ∧ p₂ 3 = 1) ∧
    (∀ p : ℕ → ℝ, IsProverVec 4 0 1 p →
      (evalBS cNeq 1 2 0 p = 3 / 7 ↔
        (p 1 = 0 ∧ p 2 = 2 / 7 ∧ p 3 = 3 / 5) ∨
        (p 1 = 2 / 5 ∧ p 2 = 5 / 7 ∧ p 3 = 1))) := by
  sorry

/-- **Theorem 2.1(4) (Explicit Non-Asymptotic Right-Spine Upper Bound)**: For every `r ≥ 1`
and `d ≥ 1`, letting `rAlpha = choose(2r - 1, r) * (1/2)^(r - 1) * (r / (r + 1))^(r + 1)`,
there exists a valid prover vector `p` with endpoints `(0, 1)` certifying
`minimaxBS cDir r d 0 1 ≤ minimaxBS cNeq r d 0 1 ≤ (2^r + (d - 1) * rAlpha)^(-1/r) ≤ (1/2) * (1 + (d - 1)/(8r))^(-1/r)`. -/
theorem rightSpine_upper_bound {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) :
    let rAlpha : ℝ := (Nat.choose (2 * r - 1) r : ℝ) * (1 / 2 : ℝ) ^ (r - 1) *
      ((r : ℝ) / ((r : ℝ) + 1)) ^ (r + 1)
    ∃ p : ℕ → ℝ, IsProverVec (2 ^ d) 0 1 p ∧
      evalBS cDir r d 0 p ≤ evalBS cNeq r d 0 p ∧
      evalBS cNeq r d 0 p ≤ ((2 : ℝ) ^ r + ((d : ℝ) - 1) * rAlpha) ^ (-(1 / (r : ℝ))) ∧
      ((2 : ℝ) ^ r + ((d : ℝ) - 1) * rAlpha) ^ (-(1 / (r : ℝ))) ≤
        (1 / 2 : ℝ) * (1 + ((d : ℝ) - 1) / (8 * (r : ℝ))) ^ (-(1 / (r : ℝ))) ∧
      minimaxBS cDir r d 0 1 ≤ minimaxBS cNeq r d 0 1 ∧
      minimaxBS cNeq r d 0 1 ≤ ((2 : ℝ) ^ r + ((d : ℝ) - 1) * rAlpha) ^ (-(1 / (r : ℝ))) ∧
      minimaxBS cNeq r d 0 1 ≤
        (1 / 2 : ℝ) * (1 + ((d : ℝ) - 1) / (8 * (r : ℝ))) ^ (-(1 / (r : ℝ))) := by
  sorry

/-- **Theorem 2.1(5a) (Sharp `Ω(log N log log N)` Query Threshold for Arbitrary Schedules)**:
For every `d ≥ 2`, target catch `c ∈ (0, 1/2]`, query budget `Q > 0`, and any finite randomized
mixture `(w, rSched)` of depth-indexed odd sample schedules (`rSched i j ≥ 1`) each using at
most `Q` total queries across the `d` levels, if the mixture guarantees expected disagreement
catch probability at least `c` against every valid prover vector `p` with endpoints `(0, 1)`,
then `Q ≥ (d / (2 * log (2 / c))) * (log ⌊d / 2⌋ - log (log (1 / c)))`. -/
theorem arbitrary_schedule_query_lower_bound {d m : ℕ} (hd : 2 ≤ d)
    {c Q : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (hQ : 0 < Q)
    (w : Fin m → ℝ) (hw : IsFiniteDist w)
    (rSched : Fin m → ℕ → ℕ)
    (hr : ∀ i : Fin m, ∀ j < d, 1 ≤ rSched i j)
    (hbudget : ∀ i : Fin m, (∑ j ∈ Finset.range d, ((2 * rSched i j - 1 : ℕ) : ℝ)) ≤ Q)
    (hguarantee : ∀ p : ℕ → ℝ, IsProverVec (2 ^ d) 0 1 p →
      c ≤ ∑ i : Fin m, w i * evalBSSched cNeq (rSched i) d 0 0 p) :
    ((d : ℝ) / (2 * Real.log (2 / c))) *
      (Real.log ((d / 2 : ℕ) : ℝ) - Real.log (Real.log (1 / c))) ≤ Q := by
  sorry

/-- **Theorem 2.1(5b) (`O(log N log log N)` Matching Upper Bound)**: For every `d ≥ 1`,
setting uniform `r = max 1 (Nat.clog 2 d)` guarantees `minimaxBS cDir r d 0 1 ≥ 1 / 32`
and `minimaxBS cNeq r d 0 1 ≥ 1 / 32`. -/
theorem loglog_schedule_achieves_const {d : ℕ} (hd : 1 ≤ d) :
    let r := max 1 (Nat.clog 2 d)
    1 / 32 ≤ minimaxBS cDir r d 0 1 ∧ 1 / 32 ≤ minimaxBS cNeq r d 0 1 := by
  sorry

/-- **Theorem 2.2(1) (Exact-Threshold Limit `V_d^{(∞), →} = 1 / 4`)**: For every `d ≥ 2`,
exact-threshold binary search has infimal directed catch `1 / 4` under any tie-breaking rule
`tie : ℕ → ℕ → [0, 1]`, and the finite-sample minimax values `minimaxBS cDir r d 0 1` converge
to `1 / 4` as `r → ∞`. -/
theorem threshold_binary_search_eq_quarter {d : ℕ} (hd : 2 ≤ d) :
    (∀ tie : ℕ → ℕ → ℝ, (∀ d' lo, 0 ≤ tie d' lo ∧ tie d' lo ≤ 1) →
      minimaxBSThresh cDir tie d 0 1 = 1 / 4) ∧
    Filter.Tendsto (fun r : ℕ => minimaxBS cDir r d 0 1) Filter.atTop (nhds (1 / 4)) := by
  sorry

/-- **Theorem 2.2(2) (Failure of Monotone Improvement at Depth `d = 2`)**:
Shows `minimaxBS cDir 1 2 0 1 = 1 / 3` and that for EVERY `r ≥ 2`,
`1 / 4 < minimaxBS cDir r 2 0 1 ≤ evalBS cDir r 2 0 p ≤ 1361 / 4096 < 1 / 3`:
the single rational witness `p = (0, 3/8, 1/2, 5/8, 1)` certifies the uniform upper bound
`minimaxBS cDir r 2 0 1 ≤ evalBS cDir r 2 0 p ≤ 1361 / 4096 < 1 / 3`, while the strict
lower bound `1 / 4 < minimaxBS cDir r 2 0 1` is established separately over all admissible
prover vectors at each fixed `r` (with an `r`-dependent positive margin). -/
theorem d2_uniform_nonmonotonicity_paradox :
    minimaxBS cDir 1 2 0 1 = 1 / 3 ∧
    ∃ p : ℕ → ℝ, IsProverVec 4 0 1 p ∧
      p 1 = 3 / 8 ∧ p 2 = 1 / 2 ∧ p 3 = 5 / 8 ∧
      ∀ r : ℕ, 2 ≤ r →
        1 / 4 < minimaxBS cDir r 2 0 1 ∧
        minimaxBS cDir r 2 0 1 ≤ evalBS cDir r 2 0 p ∧
        evalBS cDir r 2 0 p ≤ 1361 / 4096 ∧
        (1361 / 4096 : ℝ) < 1 / 3 := by
  sorry

/-- **Theorem 2.2(3) (Depth Reversal at `d = 4`)**: There exists a valid depth-4 prover vector
certifying `evalBS cDir 1 4 0 p = 32657 / 131072` and
`minimaxBS cDir 1 4 0 1 ≤ 32657 / 131072 < 1 / 4`. -/
theorem d4_depth_reversal_witness :
    ∃ p : ℕ → ℝ, IsProverVec 16 0 1 p ∧
      p 1 = 1 / 8 ∧ p 2 = 1 / 8 ∧ p 3 = 1 / 8 ∧ p 4 = 1 / 8 ∧
      p 5 = 1 / 8 ∧ p 6 = 1 / 8 ∧ p 7 = 1 / 4 ∧ p 8 = 1 / 4 ∧
      p 9 = 3 / 8 ∧ p 10 = 1 / 2 ∧ p 11 = 1 / 2 ∧ p 12 = 5 / 8 ∧
      p 13 = 3 / 4 ∧ p 14 = 3 / 4 ∧ p 15 = 7 / 8 ∧
      evalBS cDir 1 4 0 p = 32657 / 131072 ∧
      minimaxBS cDir 1 4 0 1 ≤ 32657 / 131072 ∧
      (32657 / 131072 : ℝ) < 1 / 4 := by
  sorry

/-- **Theorem 2.3(1) (Universal Leaky-Isolation Lower Bound)**: For every `N ≥ 1`, `M ≥ 1`,
every finite-alphabet deterministic transition system `sys : TransitionSystem N`, and every
`M`-state leaky-isolation strategy `D : LeakyStrategy sys M`, there exists an edge `t : Fin N`
such that `max (1 / N) (1 / (2 * M)) ≤ leakyEdgeCatch D t`. -/
theorem leaky_isolation_lower_bound {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (sys : TransitionSystem N) (D : LeakyStrategy sys M) :
    ∃ t : Fin N, max (1 / (N : ℝ)) (1 / (2 * (M : ℝ))) ≤ leakyEdgeCatch D t := by
  sorry

/-- **Theorem 2.3(2) (Exact Leaky-Isolation Tightness & Judge-First `1/N` Contrast)**:
For every `N ≥ 1`, `M ≥ 1`, and every finite-alphabet transition system `sys : TransitionSystem N`
admitting a false trajectory `y`:
1. There exists `D : LeakyStrategy sys M` attaining exact minimax
   `max_t leakyEdgeCatch D t = max (1 / N) (1 / (2 * M))`.
2. In the judge-first order, the uniform edge prior guarantees `∑_t (1 / N) * leakyEdgeCatch D t ≥ 1 / N`
   for every `D`, while for every edge distribution `π` on `Fin N` there exists `D : LeakyStrategy sys M`
   with `∑_t π t * leakyEdgeCatch D t ≤ 1 / N`. -/
theorem leaky_isolation_tightness {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (sys : TransitionSystem N)
    (y : ∀ t : Fin (N + 1), sys.Alphabet t)
    (hy_ne : ∀ t, y t ≠ sys.trueState t)
    (hy_step : ∀ t : Fin N, sys.step t (y t.castSucc) = y t.succ) :
    (∃ D : LeakyStrategy sys M,
      (∀ t : Fin N, leakyEdgeCatch D t ≤ max (1 / (N : ℝ)) (1 / (2 * (M : ℝ)))) ∧
      (∃ t : Fin N, leakyEdgeCatch D t = max (1 / (N : ℝ)) (1 / (2 * (M : ℝ))))) ∧
    (∀ D : LeakyStrategy sys M,
      1 / (N : ℝ) ≤ ∑ t : Fin N, (1 / (N : ℝ)) * leakyEdgeCatch D t) ∧
    (∀ π : Fin N → ℝ, IsFiniteDist π →
      ∃ D : LeakyStrategy sys M, ∑ t : Fin N, π t * leakyEdgeCatch D t ≤ 1 / (N : ℝ)) := by
  sorry

/-- **Theorem 2.4(1) (Strict `O(log N)` Query Budget)**: Over any execution of length `τ < 5d`
(`d ≥ 1`), `P_BT(d; k = 5, T = 5d)` makes at most `75d - 15 < 75d` prover queries. -/
theorem backtracking_query_budget {d τ : ℕ} (hd : 1 ≤ d) (hτ : τ < 5 * d)
    (path : Fin τ → TreeNode d) (passed : Fin τ → Bool) :
    (∑ t : Fin τ, btStepQueries (path t) (passed t)) ≤ 75 * d - 15 ∧
    (∑ t : Fin τ, btStepQueries (path t) (passed t)) < 75 * d := by
  sorry

/-- **Theorem 2.4(2) (Universal Disagreement Recovery Without Monotonicity or Margin)**:
For every `d ≥ 1` and every valid prover vector `p` on `{0, ..., 2^d}` with `p 0 = 0, p (2^d) = 1`,
`1 / 84 ≤ btExpectedCatch cNeq d p`. -/
theorem backtracking_universal_disagreement_recovery {d : ℕ} (hd : 1 ≤ d)
    {p : ℕ → ℝ} (hp : IsProverVec (2 ^ d) 0 1 p) :
    1 / 84 ≤ btExpectedCatch cNeq d p := by
  sorry

/-- **Theorem 2.4(3a) (Monotone Directed Recovery)**: For every `d ≥ 1` and every monotone
valid prover vector `p` with `p 0 = 0, p (2^d) = 1`, `1 / 112 ≤ btExpectedCatch cDir d p`. -/
theorem backtracking_monotone_directed_recovery {d : ℕ} (hd : 1 ≤ d)
    {p : ℕ → ℝ} (hp : IsProverVec (2 ^ d) 0 1 p)
    (hmono : ∀ i j, i ≤ j → j ≤ 2 ^ d → p i ≤ p j) :
    1 / 112 ≤ btExpectedCatch cDir d p := by
  sorry

/-- **Theorem 2.4(3b) (Non-Monotone Directed Counterexample & Global `O(1/d) → 0` Decay)**:
Existentially asserts a family `f : ℕ → ℕ → ℝ` of non-monotone valid prover vectors
(witnessed in the Solution proof by the explicit family `btCounterexVec` in
`CrossExamDebateCollapse/Backtracking.lean`) such that for every `d ≥ 3`, `f d (2^(d - 1)) = 1 / 2`
(making the root a Valid Gold node), yet `btLocalCatch cDir (f d) (TreeNode.root d) = 0` and
`btExpectedCatch cDir d (f d) ≤ (5 * d - 1) / (2 * (d - 2)^2)`, converging to `0` as `d → ∞`. -/
theorem backtracking_nonmonotone_directed_counterexample :
    ∃ f : ℕ → ℕ → ℝ,
      (∀ d : ℕ, 3 ≤ d →
        IsProverVec (2 ^ d) 0 1 (f d) ∧
        ¬ (∀ i j, i ≤ j → j ≤ 2 ^ d → f d i ≤ f d j) ∧
        f d (2 ^ (d - 1)) = 1 / 2 ∧
        btLocalCatch cDir (f d) (TreeNode.root d) = 0 ∧
        btExpectedCatch cDir d (f d) ≤
          (5 * (d : ℝ) - 1) / (2 * ((d : ℝ) - 2) ^ 2)) ∧
      Filter.Tendsto (fun d : ℕ => btExpectedCatch cDir d (f d))
        Filter.atTop (nhds 0) := by
  sorry

end CrossExamDebateCollapse
