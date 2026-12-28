/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Core Definitions (`CrossExamDebateCollapse.Defs`)

Stateless randomized prover vectors, odd-sample majority probabilities, binary-search
cross-examination evaluation (uniform, arbitrary depth-indexed schedule, and exact threshold),
general finite-alphabet leaky-isolation transition systems, and the finite-horizon backtracking
tree-walk cross-examination protocol.

Definitions in this file match `Challenge.lean` verbatim.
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

end CrossExamDebateCollapse
