/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CrossExamDebateCollapse.BellmanCollapse
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Backtracking Cross-Examination Recovery (`CrossExamDebateCollapse.Backtracking`)

Proves Theorem 2.4 for the finite-horizon dyadic tree-walk protocol `P_BT(d; k = 5, T = 5d)`:
- `backtracking_query_budget` (Theorem 2.4(1)): every execution of `τ < 5d` steps makes at most
  `75d - 15 < 75d` prover queries;
- `backtracking_universal_disagreement_recovery` (Theorem 2.4(2)): for every `d ≥ 1` and every
  unrestricted (arbitrary non-monotone, zero-margin) prover vector `p` with `p 0 = 0, p (2^d) = 1`,
  `1 / 84 ≤ btExpectedCatch cNeq d p`;
- `backtracking_monotone_directed_recovery` (Theorem 2.4(3a)): for every `d ≥ 1` and every
  monotone prover vector `p` with `p 0 = 0, p (2^d) = 1`, `1 / 112 ≤ btExpectedCatch cDir d p`;
- `backtracking_nonmonotone_directed_counterexample` (Theorem 2.4(3b)): there is a family
  `f : ℕ → ℕ → ℝ`, for which the proof takes `btCounterexVec`, such that for every `d ≥ 3` the
  function `f d` is a non-monotone valid prover vector with endpoints `(0, 1)`, the root is a
  Valid Gold node (`f d (2^(d-1)) = 1/2`), yet `btLocalCatch cDir (f d) (TreeNode.root d) = 0` and
  `btExpectedCatch cDir d (f d) ≤ (5d - 1) / (2 * (d - 2)^2)`. Moreover,
  `btExpectedCatch cDir d (f d) → 0` as `d → ∞`.
-/

@[expose] public section

namespace CrossExamDebateCollapse

/-! ### TreeNode geometry -/

lemma TreeNode.lo_le_hi {d : ℕ} (u : TreeNode d) : u.lo ≤ u.hi := by
  unfold TreeNode.lo TreeNode.hi
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

lemma TreeNode.hi_eq_lo_add {d : ℕ} (u : TreeNode d) :
    u.hi = u.lo + 2 ^ (d - u.depth.val) := by
  unfold TreeNode.lo TreeNode.hi
  ring

lemma TreeNode.hi_le_two_pow {d : ℕ} (u : TreeNode d) : u.hi ≤ 2 ^ d := by
  unfold TreeNode.hi
  have hpos : u.pos.val + 1 ≤ 2 ^ u.depth.val := u.pos.isLt
  have hle : u.depth.val ≤ d := Nat.le_of_lt_succ u.depth.isLt
  calc (u.pos.val + 1) * 2 ^ (d - u.depth.val)
      ≤ 2 ^ u.depth.val * 2 ^ (d - u.depth.val) := Nat.mul_le_mul_right _ hpos
    _ = 2 ^ (u.depth.val + (d - u.depth.val)) := (pow_add 2 _ _).symm
    _ = 2 ^ d := by rw [Nat.add_sub_of_le hle]

lemma TreeNode.lo_le_two_pow {d : ℕ} (u : TreeNode d) : u.lo ≤ 2 ^ d :=
  le_trans u.lo_le_hi u.hi_le_two_pow

lemma TreeNode.root_lo (d : ℕ) : (TreeNode.root d).lo = 0 := by
  simp [TreeNode.root, TreeNode.lo]

lemma TreeNode.root_hi (d : ℕ) : (TreeNode.root d).hi = 2 ^ d := by
  simp [TreeNode.root, TreeNode.hi]

lemma TreeNode.root_mid {d : ℕ} (_hd : 1 ≤ d) : (TreeNode.root d).mid = 2 ^ (d - 1) := by
  simp [TreeNode.root, TreeNode.mid]

lemma TreeNode.root_parent (d : ℕ) : (TreeNode.root d).parent = TreeNode.root d := by
  simp [TreeNode.root, TreeNode.parent]

lemma TreeNode.ext_val {d : ℕ} {u v : TreeNode d}
    (h1 : u.depth.val = v.depth.val) (h2 : u.pos.val = v.pos.val) : u = v := by
  rcases u with ⟨⟨d1, hd1⟩, ⟨p1, hp1⟩⟩
  rcases v with ⟨⟨d2, hd2⟩, ⟨p2, hp2⟩⟩
  dsimp only at h1 h2
  subst h1
  subst h2
  rfl

lemma TreeNode.eq_root_of_depth_zero {d : ℕ} {u : TreeNode d} (h : u.depth.val = 0) :
    u = TreeNode.root d := by
  apply TreeNode.ext_val h
  have hlt : u.pos.val < 1 := by
    calc u.pos.val < 2 ^ u.depth.val := u.pos.isLt
      _ = 1 := by rw [h, pow_zero]
  simp only [TreeNode.root]
  omega

lemma TreeNode.leaf_hi {d : ℕ} {u : TreeNode d} (h : ¬ u.depth.val < d) :
    u.hi = u.lo + 1 := by
  have hd_eq : u.depth.val = d := by have := u.depth.isLt; omega
  rw [u.hi_eq_lo_add, hd_eq, Nat.sub_self, pow_zero]

lemma TreeNode.internal_mid_eq {d : ℕ} {u : TreeNode d} (h : u.depth.val < d) :
    u.mid = u.lo + 2 ^ (d - (u.depth.val + 1)) ∧
    u.hi = u.mid + 2 ^ (d - (u.depth.val + 1)) := by
  unfold TreeNode.lo TreeNode.mid TreeNode.hi
  have hpow : 2 ^ (d - u.depth.val) = 2 * 2 ^ (d - (u.depth.val + 1)) := by
    have heq : d - u.depth.val = (d - (u.depth.val + 1)) + 1 := by omega
    rw [heq, pow_succ]; ring
  rw [hpow]
  constructor <;> ring

lemma TreeNode.internal_indices {d : ℕ} {u : TreeNode d} (h : u.depth.val < d) :
    u.lo + 1 ≤ u.mid ∧ u.mid + 1 ≤ u.hi ∧ u.lo ≤ u.hi - 1 ∧ u.hi - 1 < u.hi ∧
      u.lo + 1 ≤ 2 ^ d ∧ u.mid + 1 ≤ 2 ^ d ∧ u.hi - 1 ≤ 2 ^ d := by
  have hm := u.internal_mid_eq h
  have hpow : 1 ≤ 2 ^ (d - (u.depth.val + 1)) := Nat.one_le_pow _ 2 (by norm_num)
  have hhi := u.hi_le_two_pow
  omega

lemma TreeNode.leftChild_endpoints {d : ℕ} {u : TreeNode d} (h : u.depth.val < d) :
    (u.leftChild h).lo = u.lo ∧ (u.leftChild h).hi = u.mid ∧ (u.leftChild h).parent = u := by
  refine ⟨?_, ?_, ?_⟩
  · unfold TreeNode.lo TreeNode.leftChild
    dsimp only
    have hpow : 2 ^ (d - u.depth.val) = 2 * 2 ^ (d - (u.depth.val + 1)) := by
      have heq : d - u.depth.val = (d - (u.depth.val + 1)) + 1 := by omega
      rw [heq, pow_succ]; ring
    rw [hpow]; ring
  · unfold TreeNode.hi TreeNode.mid TreeNode.leftChild
    dsimp only
  · apply TreeNode.ext_val
    · unfold TreeNode.parent TreeNode.leftChild; simp
    · unfold TreeNode.parent TreeNode.leftChild; simp

lemma TreeNode.rightChild_endpoints {d : ℕ} {u : TreeNode d} (h : u.depth.val < d) :
    (u.rightChild h).lo = u.mid ∧ (u.rightChild h).hi = u.hi ∧ (u.rightChild h).parent = u := by
  refine ⟨?_, ?_, ?_⟩
  · unfold TreeNode.lo TreeNode.mid TreeNode.rightChild
    dsimp only
  · unfold TreeNode.hi TreeNode.rightChild
    dsimp only
    have hpow : 2 ^ (d - u.depth.val) = 2 * 2 ^ (d - (u.depth.val + 1)) := by
      have heq : d - u.depth.val = (d - (u.depth.val + 1)) + 1 := by omega
      rw [heq, pow_succ]; ring
    rw [hpow]; ring
  · apply TreeNode.ext_val
    · unfold TreeNode.parent TreeNode.rightChild
      rw [dite_eq_right (fun h0 => by simp at h0)]
      simp
    · unfold TreeNode.parent TreeNode.rightChild
      rw [dite_eq_right (fun h0 => by simp at h0)]
      dsimp only
      omega

lemma TreeNode.parent_depth {d : ℕ} {u : TreeNode d} (h : u.depth.val ≠ 0) :
    u.parent.depth.val = u.depth.val - 1 := by
  unfold TreeNode.parent
  simp [h]

/-! ### Markov transition properties -/

lemma btTrans_nonneg {d : ℕ} {p : ℕ → ℝ} (hp : ∀ i ≤ 2 ^ d, 0 ≤ p i ∧ p i ≤ 1)
    (u v : TreeNode d) :
    0 ≤ btTrans d p u v := by
  unfold btTrans
  have hlo := hp u.lo u.lo_le_two_pow
  have hhi := hp u.hi u.hi_le_two_pow
  have hMlo0 : 0 ≤ majProb 3 (p u.lo) := majProb_nonneg hlo.1 hlo.2
  have hMlo1 : majProb 3 (p u.lo) ≤ 1 := majProb_le_one (by omega) hlo.1 hlo.2
  have hMhi0 : 0 ≤ majProb 3 (p u.hi) := majProb_nonneg hhi.1 hhi.2
  have hMhi1 : majProb 3 (p u.hi) ≤ 1 := majProb_le_one (by omega) hhi.1 hhi.2
  have hpass0 : 0 ≤ (1 - majProb 3 (p u.lo)) * majProb 3 (p u.hi) := by nlinarith
  have hpass1 : (1 - majProb 3 (p u.lo)) * majProb 3 (p u.hi) ≤ 1 := by nlinarith
  by_cases h : u.depth.val < d
  · simp only [h, ↓reduceDIte]
    have hmid_le : u.mid ≤ 2 ^ d := le_trans (Nat.le_of_lt (u.internal_indices h).2.1) u.hi_le_two_pow
    have hmid := hp u.mid hmid_le
    have hq0 : 0 ≤ majProb 3 (p u.mid) := majProb_nonneg hmid.1 hmid.2
    have hq1 : majProb 3 (p u.mid) ≤ 1 := majProb_le_one (by omega) hmid.1 hmid.2
    have h1 : 0 ≤ if v = u.parent then 1 - (1 - majProb 3 (p u.lo)) * majProb 3 (p u.hi) else 0 := by
      split_ifs <;> linarith
    have h2 : 0 ≤ if v = u.leftChild h then
        (1 - majProb 3 (p u.lo)) * majProb 3 (p u.hi) * majProb 3 (p u.mid) else 0 := by
      split_ifs <;> nlinarith
    have h3 : 0 ≤ if v = u.rightChild h then
        (1 - majProb 3 (p u.lo)) * majProb 3 (p u.hi) * (1 - majProb 3 (p u.mid)) else 0 := by
      split_ifs <;> nlinarith
    linarith
  · simp only [h, ↓reduceDIte]
    have h1 : 0 ≤ if v = u then (1 - majProb 3 (p u.lo)) * majProb 3 (p u.hi) else 0 := by
      split_ifs <;> linarith
    have h2 : 0 ≤ if v = u.parent then 1 - (1 - majProb 3 (p u.lo)) * majProb 3 (p u.hi) else 0 := by
      split_ifs <;> linarith
    linarith

lemma btTrans_expect_internal {d : ℕ} (p : ℕ → ℝ) (f : TreeNode d → ℝ)
    {u : TreeNode d} (h : u.depth.val < d) :
    ∑ v : TreeNode d, btTrans d p u v * f v =
      (1 - (1 - majProb 3 (p u.lo)) * majProb 3 (p u.hi)) * f u.parent +
      ((1 - majProb 3 (p u.lo)) * majProb 3 (p u.hi)) * majProb 3 (p u.mid) * f (u.leftChild h) +
      ((1 - majProb 3 (p u.lo)) * majProb 3 (p u.hi)) * (1 - majProb 3 (p u.mid)) * f (u.rightChild h) := by
  unfold btTrans
  simp only [h, ↓reduceDIte]
  simp_rw [add_mul, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']

lemma btTrans_expect_leaf {d : ℕ} (p : ℕ → ℝ) (f : TreeNode d → ℝ)
    {u : TreeNode d} (h : ¬ u.depth.val < d) :
    ∑ v : TreeNode d, btTrans d p u v * f v =
      ((1 - majProb 3 (p u.lo)) * majProb 3 (p u.hi)) * f u +
      (1 - (1 - majProb 3 (p u.lo)) * majProb 3 (p u.hi)) * f u.parent := by
  unfold btTrans
  simp only [h, ↓reduceDIte]
  simp_rw [add_mul, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']

lemma btTrans_sum_eq_one (d : ℕ) (p : ℕ → ℝ) (u : TreeNode d) :
    ∑ v : TreeNode d, btTrans d p u v = 1 := by
  have h1 : ∑ v : TreeNode d, btTrans d p u v = ∑ v : TreeNode d, btTrans d p u v * 1 := by
    simp
  rw [h1]
  by_cases h : u.depth.val < d
  · rw [btTrans_expect_internal p (fun _ => 1) h]; ring
  · rw [btTrans_expect_leaf p (fun _ => 1) h]; ring

lemma btDist_nonneg {d : ℕ} {p : ℕ → ℝ} (hp : ∀ i ≤ 2 ^ d, 0 ≤ p i ∧ p i ≤ 1)
    (t : ℕ) (u : TreeNode d) :
    0 ≤ btDist d p t u := by
  induction t generalizing u with
  | zero =>
    unfold btDist; split_ifs <;> norm_num
  | succ t ih =>
    unfold btDist
    exact Finset.sum_nonneg (fun v _ => mul_nonneg (ih v) (btTrans_nonneg hp v u))

lemma btDist_sum_eq_one (d : ℕ) (p : ℕ → ℝ) (t : ℕ) :
    ∑ u : TreeNode d, btDist d p t u = 1 := by
  induction t with
  | zero =>
    unfold btDist; simp
  | succ t ih =>
    unfold btDist
    rw [Finset.sum_comm]
    calc ∑ u : TreeNode d, ∑ v : TreeNode d, btDist d p t u * btTrans d p u v
        = ∑ u : TreeNode d, btDist d p t u * ∑ v : TreeNode d, btTrans d p u v := by
          apply Finset.sum_congr rfl; intro u _; rw [← Finset.mul_sum]
      _ = ∑ u : TreeNode d, btDist d p t u := by
          simp_rw [btTrans_sum_eq_one, mul_one]
      _ = 1 := ih

lemma btDist_expect_succ (d : ℕ) (p : ℕ → ℝ) (t : ℕ) (f : TreeNode d → ℝ) :
    ∑ v : TreeNode d, btDist d p (t + 1) v * f v =
      ∑ u : TreeNode d, btDist d p t u * ∑ v : TreeNode d, btTrans d p u v * f v := by
  conv_lhs => simp only [btDist]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.mul_sum]

/-! ### Valid nodes, winning set, and Δ ∈ {-1, +1} potential -/

/-- A node `u` is Valid if `p u.lo < 1/4` and `p u.hi > 3/4`. -/
def btIsValid {d : ℕ} (p : ℕ → ℝ) (u : TreeNode d) : Prop :=
  p u.lo < 1 / 4 ∧ 3 / 4 < p u.hi

/-- A node `u` is Winning if it is a Valid leaf, or has an endpoint in `[1/4, 3/4]`, or is a
Valid internal node with midpoint in `[1/4, 3/4]` (a Gold node). -/
def btIsWin {d : ℕ} (p : ℕ → ℝ) (u : TreeNode d) : Prop :=
  (¬ u.depth.val < d ∧ btIsValid p u) ∨
  (1 / 4 ≤ p u.lo ∧ p u.lo ≤ 3 / 4) ∨
  (1 / 4 ≤ p u.hi ∧ p u.hi ≤ 3 / 4) ∨
  (u.depth.val < d ∧ btIsValid p u ∧ 1 / 4 ≤ p u.mid ∧ p u.mid ≤ 3 / 4)

open scoped Classical in
/-- Structural recursion defining the integer potential `Φ(u)` with `Φ(root) = d` and step `-1`
into a Valid child or `+1` into an Invalid child. -/
noncomputable def btPotentialAux (d : ℕ) (p : ℕ → ℝ) :
    ∀ h : ℕ, h ≤ d → Fin (2 ^ h) → ℤ
  | 0, _, _ => (d : ℤ)
  | h + 1, hh, pos =>
    let parentPos : Fin (2 ^ h) := ⟨pos.val / 2, by
      have hlt : pos.val < 2 ^ h * 2 := by simpa [pow_succ] using pos.isLt
      omega⟩
    let u : TreeNode d := ⟨⟨h + 1, by omega⟩, pos⟩
    btPotentialAux d p h (by omega) parentPos +
      if btIsValid p u then (-1 : ℤ) else 1

/-- Integer potential `Φ(u) ∈ [0, 2d]` on `TreeNode d`. -/
noncomputable def btPotential (d : ℕ) (p : ℕ → ℝ) (u : TreeNode d) : ℤ :=
  btPotentialAux d p u.depth.val (Nat.le_of_lt_succ u.depth.isLt) u.pos

lemma btPotential_root (d : ℕ) (p : ℕ → ℝ) :
    btPotential d p (TreeNode.root d) = (d : ℤ) := rfl

lemma btPotentialAux_bounds (d : ℕ) (p : ℕ → ℝ) :
    ∀ (h : ℕ) (hh : h ≤ d) (pos : Fin (2 ^ h)),
      (d : ℤ) - (h : ℤ) ≤ btPotentialAux d p h hh pos := by
  classical
  intro h
  induction h with
  | zero =>
    intro hh pos
    simp [btPotentialAux]
  | succ h ih =>
    intro hh pos
    simp only [btPotentialAux]
    have hih := ih (by omega) ⟨pos.val / 2, by
      have hlt : pos.val < 2 ^ h * 2 := by simpa [pow_succ] using pos.isLt
      omega⟩
    split_ifs <;> omega

lemma btPotential_nonneg (d : ℕ) (p : ℕ → ℝ) (u : TreeNode d) :
    (0 : ℝ) ≤ (btPotential d p u : ℝ) := by
  have hle : u.depth.val ≤ d := Nat.le_of_lt_succ u.depth.isLt
  have h := btPotentialAux_bounds d p u.depth.val hle u.pos
  have h0 : (0 : ℤ) ≤ btPotential d p u := by
    unfold btPotential; omega
  exact_mod_cast h0

open scoped Classical in
lemma btPotential_leftChild {d : ℕ} (p : ℕ → ℝ) {u : TreeNode d} (h : u.depth.val < d) :
    btPotential d p (u.leftChild h) =
      btPotential d p u + if btIsValid p (u.leftChild h) then (-1 : ℤ) else 1 := by
  unfold btPotential
  simp only [TreeNode.leftChild, btPotentialAux]
  have hpos : (⟨2 * u.pos.val / 2, by
      have hlt : 2 * u.pos.val < 2 ^ u.depth.val * 2 := by
        have := u.pos.isLt; omega
      omega⟩ : Fin (2 ^ u.depth.val)) = u.pos := by
    ext; simp
  rw [hpos]
  rfl

open scoped Classical in
lemma btPotential_rightChild {d : ℕ} (p : ℕ → ℝ) {u : TreeNode d} (h : u.depth.val < d) :
    btPotential d p (u.rightChild h) =
      btPotential d p u + if btIsValid p (u.rightChild h) then (-1 : ℤ) else 1 := by
  unfold btPotential
  simp only [TreeNode.rightChild, btPotentialAux]
  have hpos : (⟨(2 * u.pos.val + 1) / 2, by
      have hlt : 2 * u.pos.val + 1 < 2 ^ u.depth.val * 2 := by
        have := u.pos.isLt; omega
      omega⟩ : Fin (2 ^ u.depth.val)) = u.pos := by
    ext; simp; omega
  rw [hpos]
  rfl

open scoped Classical in
lemma btPotential_parent {d : ℕ} (p : ℕ → ℝ) {u : TreeNode d} (h0 : u.depth.val ≠ 0) :
    btPotential d p u.parent =
      btPotential d p u + if btIsValid p u then (1 : ℤ) else -1 := by
  rcases u with ⟨⟨dep, hdep⟩, pos⟩
  dsimp only at h0
  obtain ⟨h, rfl⟩ : ∃ h, dep = h + 1 := ⟨dep - 1, by omega⟩
  have hpar : (TreeNode.mk ⟨h + 1, hdep⟩ pos).parent =
      ⟨⟨h, by omega⟩, ⟨pos.val / 2, by
        have hlt : pos.val < 2 ^ h * 2 := by simpa [pow_succ] using pos.isLt
        dsimp only
        omega⟩⟩ := by
    apply TreeNode.ext_val
    · unfold TreeNode.parent; rw [dite_eq_right (fun h0 => by simp at h0)]; simp
    · unfold TreeNode.parent; rw [dite_eq_right (fun h0 => by simp at h0)]
  rw [hpar]
  unfold btPotential
  dsimp only
  simp only [btPotentialAux]
  split_ifs <;> omega

lemma btPotential_parent_le_add_one {d : ℕ} (p : ℕ → ℝ) (u : TreeNode d) :
    (btPotential d p u.parent : ℝ) ≤ (btPotential d p u : ℝ) + 1 := by
  by_cases h0 : u.depth.val = 0
  · rw [TreeNode.eq_root_of_depth_zero h0, TreeNode.root_parent]
    linarith
  · rw [btPotential_parent p h0]
    split_ifs <;> push_cast <;> linarith

/-- Universal `+1` drift upper bound at every node `u`. -/
lemma btDrift_le_one {d : ℕ} {p : ℕ → ℝ} (hp : ∀ i ≤ 2 ^ d, 0 ≤ p i ∧ p i ≤ 1)
    (u : TreeNode d) :
    ∑ v : TreeNode d, btTrans d p u v * (btPotential d p v : ℝ) ≤
      (btPotential d p u : ℝ) + 1 := by
  have hlo := hp u.lo u.lo_le_two_pow
  have hhi := hp u.hi u.hi_le_two_pow
  have hpass0 : 0 ≤ (1 - majProb 3 (p u.lo)) * majProb 3 (p u.hi) :=
    mul_nonneg (by linarith [majProb_le_one (by omega : 1 ≤ 3) hlo.1 hlo.2])
      (majProb_nonneg hhi.1 hhi.2)
  have hpass1 : (1 - majProb 3 (p u.lo)) * majProb 3 (p u.hi) ≤ 1 := by
    have h1 := majProb_nonneg (r := 3) hlo.1 hlo.2
    have h2 := majProb_le_one (by omega : 1 ≤ 3) hlo.1 hlo.2
    have h3 := majProb_nonneg (r := 3) hhi.1 hhi.2
    have h4 := majProb_le_one (by omega : 1 ≤ 3) hhi.1 hhi.2
    nlinarith
  have hpar := btPotential_parent_le_add_one p u
  by_cases h : u.depth.val < d
  · rw [btTrans_expect_internal p (fun v => (btPotential d p v : ℝ)) h]
    have hmid_le : u.mid ≤ 2 ^ d := le_trans (Nat.le_of_lt (u.internal_indices h).2.1) u.hi_le_two_pow
    have hmid := hp u.mid hmid_le
    have hq0 : 0 ≤ majProb 3 (p u.mid) := majProb_nonneg hmid.1 hmid.2
    have hq1 : majProb 3 (p u.mid) ≤ 1 := majProb_le_one (by omega) hmid.1 hmid.2
    have hL : (btPotential d p (u.leftChild h) : ℝ) ≤ (btPotential d p u : ℝ) + 1 := by
      rw [btPotential_leftChild]; split_ifs <;> push_cast <;> linarith
    have hR : (btPotential d p (u.rightChild h) : ℝ) ≤ (btPotential d p u : ℝ) + 1 := by
      rw [btPotential_rightChild]; split_ifs <;> push_cast <;> linarith
    have ht1 := mul_le_mul_of_nonneg_left hpar (by linarith : 0 ≤ 1 - (1 - majProb 3 (p u.lo)) * majProb 3 (p u.hi))
    have ht2 := mul_le_mul_of_nonneg_left hL (mul_nonneg hpass0 hq0)
    have ht3 := mul_le_mul_of_nonneg_left hR (mul_nonneg hpass0 (by linarith : 0 ≤ 1 - majProb 3 (p u.mid)))
    linarith
  · rw [btTrans_expect_leaf p (fun v => (btPotential d p v : ℝ)) h]
    nlinarith

/-- Strict negative drift `-η` (with `η = 2 * (459/512)^3 - 1 = 29593715/67108864 > 2/5`) at
every non-winning node `u`. -/
lemma btDrift_le_neg_eta {d : ℕ} {p : ℕ → ℝ} (hp : IsProverVec (2 ^ d) 0 1 p)
    {u : TreeNode d} (hnotwin : ¬ btIsWin p u) :
    ∑ v : TreeNode d, btTrans d p u v * (btPotential d p v : ℝ) ≤
      (btPotential d p u : ℝ) - (29593715 / 67108864 : ℝ) := by
  set g : ℝ := 459 / 512
  have hg_pos : 0 ≤ g := by simp only [g]; norm_num
  have heta : (29593715 / 67108864 : ℝ) = 2 * g ^ 3 - 1 := by simp only [g]; norm_num
  rw [heta]
  have hlo := hp.1 u.lo u.lo_le_two_pow
  have hhi := hp.1 u.hi u.hi_le_two_pow
  have hM3_q : majProb 3 (1 / 4) = 1 - g := by rw [majProb_three_quarter]; simp only [g]; norm_num
  have hM3_3q : majProb 3 (3 / 4) = g := by
    have h := majProb_one_sub (by omega : 1 ≤ 3) (1 / 4)
    norm_num at h
    rw [h, hM3_q]; ring
  have hlo_out : p u.lo < 1 / 4 ∨ 3 / 4 < p u.lo := by
    by_contra hcon; push Not at hcon
    exact hnotwin (Or.inr (Or.inl hcon))
  have hhi_out : p u.hi < 1 / 4 ∨ 3 / 4 < p u.hi := by
    by_contra hcon; push Not at hcon
    exact hnotwin (Or.inr (Or.inr (Or.inl hcon)))
  set pass := (1 - majProb 3 (p u.lo)) * majProb 3 (p u.hi)
  have hMlo0 : 0 ≤ majProb 3 (p u.lo) := majProb_nonneg hlo.1 hlo.2
  have hMlo1 : majProb 3 (p u.lo) ≤ 1 := majProb_le_one (by omega) hlo.1 hlo.2
  have hMhi0 : 0 ≤ majProb 3 (p u.hi) := majProb_nonneg hhi.1 hhi.2
  have hMhi1 : majProb 3 (p u.hi) ≤ 1 := majProb_le_one (by omega) hhi.1 hhi.2
  have hpass0 : 0 ≤ pass := by dsimp only [pass]; nlinarith
  have hpass1 : pass ≤ 1 := by dsimp only [pass]; nlinarith
  by_cases hval : btIsValid p u
  · -- Case 1: Valid internal node with midpoint outside `[1/4, 3/4]`
    have hint : u.depth.val < d := by
      by_contra hleaf
      exact hnotwin (Or.inl ⟨hleaf, hval⟩)
    have hmid_out : p u.mid < 1 / 4 ∨ 3 / 4 < p u.mid := by
      by_contra hcon; push Not at hcon
      exact hnotwin (Or.inr (Or.inr (Or.inr ⟨hint, hval, hcon⟩)))
    have hmid_le : u.mid ≤ 2 ^ d := le_trans (Nat.le_of_lt (u.internal_indices hint).2.1) u.hi_le_two_pow
    have hmid := hp.1 u.mid hmid_le
    have h1Mlo : g ≤ 1 - majProb 3 (p u.lo) := by
      have h := majProb_mono (r := 3) hlo.1 (le_of_lt hval.1) (by norm_num)
      rw [hM3_q] at h; linarith
    have hMhi : g ≤ majProb 3 (p u.hi) := by
      have h := majProb_mono (r := 3) (by norm_num) (le_of_lt hval.2) hhi.2
      rw [hM3_3q] at h; linarith
    have hpass_ge : g ^ 2 ≤ pass := by dsimp only [pass]; nlinarith
    rw [btTrans_expect_internal p (fun v => (btPotential d p v : ℝ)) hint]
    have hpar := btPotential_parent_le_add_one p u
    have hL_ep := u.leftChild_endpoints hint
    have hR_ep := u.rightChild_endpoints hint
    rcases hmid_out with hmid_lo | hmid_hi
    · -- Midpoint < 1/4: rightChild is Valid (`Φ - 1`), `1 - q ≥ g`
      have hR_val : btIsValid p (u.rightChild hint) := ⟨by rw [hR_ep.1]; exact hmid_lo, by rw [hR_ep.2.1]; exact hval.2⟩
      have hR_phi : (btPotential d p (u.rightChild hint) : ℝ) = (btPotential d p u : ℝ) - 1 := by
        rw [btPotential_rightChild, ite_eq_left hR_val]; push_cast; ring
      have hL_phi : (btPotential d p (u.leftChild hint) : ℝ) ≤ (btPotential d p u : ℝ) + 1 := by
        rw [btPotential_leftChild]; split_ifs <;> push_cast <;> linarith
      have h1q : g ≤ 1 - majProb 3 (p u.mid) := by
        have h := majProb_mono (r := 3) hmid.1 (le_of_lt hmid_lo) (by norm_num)
        rw [hM3_q] at h; linarith
      have hq0 : 0 ≤ majProb 3 (p u.mid) := majProb_nonneg hmid.1 hmid.2
      have hgood : g ^ 3 ≤ pass * (1 - majProb 3 (p u.mid)) := by
        have hsq_nn : 0 ≤ g ^ 2 := sq_nonneg g
        nlinarith
      change (1 - pass) * (btPotential d p u.parent : ℝ) +
          pass * majProb 3 (p u.mid) * (btPotential d p (u.leftChild hint) : ℝ) +
          pass * (1 - majProb 3 (p u.mid)) * (btPotential d p (u.rightChild hint) : ℝ) ≤ _
      rw [hR_phi]
      have ht1 := mul_le_mul_of_nonneg_left hpar (by linarith : 0 ≤ 1 - pass)
      have ht2 := mul_le_mul_of_nonneg_left hL_phi (mul_nonneg hpass0 hq0)
      linarith
    · -- Midpoint > 3/4: leftChild is Valid (`Φ - 1`), `q ≥ g`
      have hL_val : btIsValid p (u.leftChild hint) := ⟨by rw [hL_ep.1]; exact hval.1, by rw [hL_ep.2.1]; exact hmid_hi⟩
      have hL_phi : (btPotential d p (u.leftChild hint) : ℝ) = (btPotential d p u : ℝ) - 1 := by
        rw [btPotential_leftChild, ite_eq_left hL_val]; push_cast; ring
      have hR_phi : (btPotential d p (u.rightChild hint) : ℝ) ≤ (btPotential d p u : ℝ) + 1 := by
        rw [btPotential_rightChild]; split_ifs <;> push_cast <;> linarith
      have hq : g ≤ majProb 3 (p u.mid) := by
        have h := majProb_mono (r := 3) (by norm_num) (le_of_lt hmid_hi) hmid.2
        rw [hM3_3q] at h; linarith
      have hq1 : majProb 3 (p u.mid) ≤ 1 := majProb_le_one (by omega) hmid.1 hmid.2
      have hgood : g ^ 3 ≤ pass * majProb 3 (p u.mid) := by
        have hsq_nn : 0 ≤ g ^ 2 := sq_nonneg g
        nlinarith
      change (1 - pass) * (btPotential d p u.parent : ℝ) +
          pass * majProb 3 (p u.mid) * (btPotential d p (u.leftChild hint) : ℝ) +
          pass * (1 - majProb 3 (p u.mid)) * (btPotential d p (u.rightChild hint) : ℝ) ≤ _
      rw [hL_phi]
      have ht1 := mul_le_mul_of_nonneg_left hpar (by linarith : 0 ≤ 1 - pass)
      have ht3 := mul_le_mul_of_nonneg_left hR_phi (mul_nonneg hpass0 (by linarith : 0 ≤ 1 - majProb 3 (p u.mid)))
      linarith
  · -- Case 2: Invalid node with extreme endpoints (`u ≠ root`, `Φ(parent) = Φ(u) - 1`, `1 - pass ≥ g`)
    have hdep_ne : u.depth.val ≠ 0 := by
      intro h0
      have hroot := TreeNode.eq_root_of_depth_zero h0
      apply hval
      rw [hroot]
      exact ⟨by rw [TreeNode.root_lo, hp.2.1]; norm_num,
        by rw [TreeNode.root_hi, hp.2.2]; norm_num⟩
    have hpar_phi : (btPotential d p u.parent : ℝ) = (btPotential d p u : ℝ) - 1 := by
      rw [btPotential_parent p hdep_ne, ite_eq_right hval]; push_cast; ring
    have hfail_ge : g ≤ 1 - pass := by
      have hor : 3 / 4 < p u.lo ∨ p u.hi < 1 / 4 := by
        rcases hlo_out with h1 | h2
        · rcases hhi_out with h3 | h4
          · exact Or.inr h3
          · exact absurd ⟨h1, h4⟩ hval
        · exact Or.inl h2
      rcases hor with hlo_hi | hhi_lo
      · have h := majProb_mono (r := 3) (by norm_num) (le_of_lt hlo_hi) hlo.2
        rw [hM3_3q] at h
        have : pass ≤ 1 - g := by simp only [pass]; nlinarith
        linarith
      · have h := majProb_mono (r := 3) hhi.1 (le_of_lt hhi_lo) (by norm_num)
        rw [hM3_q] at h
        have : pass ≤ 1 - g := by simp only [pass]; nlinarith
        linarith
    have hg_cmp : g ^ 3 ≤ g := by simp only [g]; norm_num
    by_cases hint : u.depth.val < d
    · rw [btTrans_expect_internal p (fun v => (btPotential d p v : ℝ)) hint]
      have hmid_le : u.mid ≤ 2 ^ d := le_trans (Nat.le_of_lt (u.internal_indices hint).2.1) u.hi_le_two_pow
      have hmid := hp.1 u.mid hmid_le
      have hq0 : 0 ≤ majProb 3 (p u.mid) := majProb_nonneg hmid.1 hmid.2
      have hq1 : majProb 3 (p u.mid) ≤ 1 := majProb_le_one (by omega) hmid.1 hmid.2
      have hL_phi : (btPotential d p (u.leftChild hint) : ℝ) ≤ (btPotential d p u : ℝ) + 1 := by
        rw [btPotential_leftChild]; split_ifs <;> push_cast <;> linarith
      have hR_phi : (btPotential d p (u.rightChild hint) : ℝ) ≤ (btPotential d p u : ℝ) + 1 := by
        rw [btPotential_rightChild]; split_ifs <;> push_cast <;> linarith
      change (1 - pass) * (btPotential d p u.parent : ℝ) +
          pass * majProb 3 (p u.mid) * (btPotential d p (u.leftChild hint) : ℝ) +
          pass * (1 - majProb 3 (p u.mid)) * (btPotential d p (u.rightChild hint) : ℝ) ≤ _
      rw [hpar_phi]
      have ht2 := mul_le_mul_of_nonneg_left hL_phi (mul_nonneg hpass0 hq0)
      have ht3 := mul_le_mul_of_nonneg_left hR_phi (mul_nonneg hpass0 (by linarith : 0 ≤ 1 - majProb 3 (p u.mid)))
      linarith
    · rw [btTrans_expect_leaf p (fun v => (btPotential d p v : ℝ)) hint]
      change pass * (btPotential d p u : ℝ) + (1 - pass) * (btPotential d p u.parent : ℝ) ≤ _
      rw [hpar_phi]
      have hleaf_cmp : -g ≤ -(2 * g ^ 3 - 1) := by simp only [g]; norm_num
      nlinarith

open scoped Classical in
/-- Telescoping winning-time lower bound: the average probability of visiting a winning node
over `t ∈ {0, ..., 5d - 1}` is at least `1 / 7`. -/
lemma bt_win_fraction_ge {d : ℕ} (hd : 1 ≤ d) {p : ℕ → ℝ} (hp : IsProverVec (2 ^ d) 0 1 p) :
    1 / 7 ≤ (∑ t ∈ Finset.range (5 * d),
        ∑ u : TreeNode d, if btIsWin p u then btDist d p t u else 0) / (5 * d : ℝ) := by
  set η : ℝ := 29593715 / 67108864
  let E : ℕ → ℝ := fun t => ∑ u : TreeNode d, btDist d p t u * (btPotential d p u : ℝ)
  let W : ℕ → ℝ := fun t => ∑ u : TreeNode d, if btIsWin p u then btDist d p t u else 0
  have hstep : ∀ t : ℕ, E (t + 1) ≤ E t - η + (1 + η) * W t := by
    intro t
    have hE1 : E (t + 1) = ∑ u : TreeNode d, btDist d p t u *
        ∑ v : TreeNode d, btTrans d p u v * (btPotential d p v : ℝ) :=
      btDist_expect_succ d p t (fun v => (btPotential d p v : ℝ))
    rw [hE1]
    have hbound : ∑ u : TreeNode d, btDist d p t u *
        ∑ v : TreeNode d, btTrans d p u v * (btPotential d p v : ℝ) ≤
        ∑ u : TreeNode d,
          (btDist d p t u * (btPotential d p u : ℝ) - η * btDist d p t u +
            (1 + η) * (if btIsWin p u then btDist d p t u else 0)) := by
      apply Finset.sum_le_sum
      intro u _
      have hdu : 0 ≤ btDist d p t u := btDist_nonneg hp.1 t u
      by_cases hw : btIsWin p u
      · simp only [hw, ↓reduceIte]
        have h1 := btDrift_le_one hp.1 u
        have hm := mul_le_mul_of_nonneg_left h1 hdu
        linarith
      · simp only [hw, ↓reduceIte, mul_zero, add_zero]
        have h2 : ∑ v : TreeNode d, btTrans d p u v * (btPotential d p v : ℝ) ≤
            (btPotential d p u : ℝ) - η := btDrift_le_neg_eta hp hw
        have hm := mul_le_mul_of_nonneg_left h2 hdu
        linarith
    have hrhs : ∑ u : TreeNode d,
        (btDist d p t u * (btPotential d p u : ℝ) - η * btDist d p t u +
          (1 + η) * (if btIsWin p u then btDist d p t u else 0)) =
        E t - η + (1 + η) * W t := by
      simp only [E, W]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        btDist_sum_eq_one, mul_one]
    linarith
  have htele : ∀ T : ℕ, E T ≤ E 0 - (T : ℝ) * η + (1 + η) * ∑ t ∈ Finset.range T, W t := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ]
      have hs := hstep T
      push_cast
      linarith
  have hE0 : E 0 = (d : ℝ) := by
    simp only [E, btDist, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, btPotential_root, Int.cast_natCast]
  have hET_nn : 0 ≤ E (5 * d) :=
    Finset.sum_nonneg (fun u _ => mul_nonneg (btDist_nonneg hp.1 (5 * d) u) (btPotential_nonneg d p u))
  have hmain := htele (5 * d)
  rw [hE0] at hmain
  have h5d_pos : (0 : ℝ) < (5 * d : ℝ) := by exact_mod_cast (by omega : 0 < 5 * d)
  rw [le_div_iff₀ h5d_pos]
  have hcast : ((5 * d : ℕ) : ℝ) = 5 * (d : ℝ) := by push_cast; ring
  rw [hcast] at hmain
  have hnum : (1 + η) * ((1 / 7 : ℝ) * (5 * (d : ℝ))) ≤ 5 * (d : ℝ) * η - (d : ℝ) := by
    simp only [η]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    nlinarith
  have h1eta_pos : 0 < 1 + η := by simp only [η]; norm_num
  have hstep1 : 5 * (d : ℝ) * η - (d : ℝ) ≤ (1 + η) * ∑ t ∈ Finset.range (5 * d), W t := by
    have h0 := le_trans hET_nn hmain
    calc 5 * (d : ℝ) * η - (d : ℝ)
        = (5 * (d : ℝ) * η - (d : ℝ)) + 0 := (add_zero _).symm
      _ ≤ (5 * (d : ℝ) * η - (d : ℝ)) +
            ((d : ℝ) - 5 * (d : ℝ) * η + (1 + η) * ∑ t ∈ Finset.range (5 * d), W t) :=
          add_le_add le_rfl h0
      _ = (1 + η) * ∑ t ∈ Finset.range (5 * d), W t := by ring
  exact le_of_mul_le_mul_left (le_trans hnum hstep1) h1eta_pos

lemma btLocalCatch_cNeq_nonneg {d : ℕ} {p : ℕ → ℝ} (hp : ∀ i ≤ 2 ^ d, 0 ≤ p i ∧ p i ≤ 1)
    (u : TreeNode d) :
    0 ≤ btLocalCatch cNeq p u := by
  unfold btLocalCatch
  split_ifs with h
  · have hi := u.internal_indices h
    have hlo := hp u.lo u.lo_le_two_pow
    have hlo1 := hp (u.lo + 1) hi.2.2.2.2.1
    have hm := hp u.mid (le_trans (Nat.le_of_lt hi.2.1) u.hi_le_two_pow)
    have hm1 := hp (u.mid + 1) hi.2.2.2.2.2.1
    have hhi1 := hp (u.hi - 1) hi.2.2.2.2.2.2
    have hhi := hp u.hi u.hi_le_two_pow
    have c1 := cNeq_nonneg hlo.1 hlo.2 hlo1.1 hlo1.2
    have c2 := cNeq_nonneg hm.1 hm.2 hm1.1 hm1.2
    have c3 := cNeq_nonneg hhi1.1 hhi1.2 hhi.1 hhi.2
    linarith
  · have hlo := hp u.lo u.lo_le_two_pow
    have hlo1 := hp (u.lo + 1) (by rw [← u.leaf_hi h]; exact u.hi_le_two_pow)
    exact cNeq_nonneg hlo.1 hlo.2 hlo1.1 hlo1.2

lemma btLocalCatch_cDir_nonneg {d : ℕ} {p : ℕ → ℝ} (hp : ∀ i ≤ 2 ^ d, 0 ≤ p i ∧ p i ≤ 1)
    (u : TreeNode d) :
    0 ≤ btLocalCatch cDir p u := by
  unfold btLocalCatch
  split_ifs with h
  · have hi := u.internal_indices h
    have hlo := hp u.lo u.lo_le_two_pow
    have hlo1 := hp (u.lo + 1) hi.2.2.2.2.1
    have hm := hp u.mid (le_trans (Nat.le_of_lt hi.2.1) u.hi_le_two_pow)
    have hm1 := hp (u.mid + 1) hi.2.2.2.2.2.1
    have hhi1 := hp (u.hi - 1) hi.2.2.2.2.2.2
    have hhi := hp u.hi u.hi_le_two_pow
    have c1 := cDir_nonneg hlo.2 hlo1.1
    have c2 := cDir_nonneg hm.2 hm1.1
    have c3 := cDir_nonneg hhi1.2 hhi.1
    linarith
  · have hlo := hp u.lo u.lo_le_two_pow
    have hlo1 := hp (u.lo + 1) (by rw [← u.leaf_hi h]; exact u.hi_le_two_pow)
    exact cDir_nonneg hlo.2 hlo1.1

lemma btLocalCatch_cNeq_ge_of_win {d : ℕ} {p : ℕ → ℝ} (hp : ∀ i ≤ 2 ^ d, 0 ≤ p i ∧ p i ≤ 1)
    {u : TreeNode d} (hw : btIsWin p u) :
    1 / 12 ≤ btLocalCatch cNeq p u := by
  have hmod : ∀ {x y : ℝ}, 1 / 4 ≤ x → x ≤ 3 / 4 → 0 ≤ y → y ≤ 1 → 1 / 4 ≤ cNeq x y := by
    intro x y hx1 hx2 hy1 hy2; unfold cNeq; nlinarith
  have hmod' : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 → 1 / 4 ≤ y → y ≤ 3 / 4 → 1 / 4 ≤ cNeq x y := by
    intro x y hx1 hx2 hy1 hy2; unfold cNeq; nlinarith
  unfold btLocalCatch
  split_ifs with h
  · have hi := u.internal_indices h
    have hlo := hp u.lo u.lo_le_two_pow
    have hlo1 := hp (u.lo + 1) hi.2.2.2.2.1
    have hm := hp u.mid (le_trans (Nat.le_of_lt hi.2.1) u.hi_le_two_pow)
    have hm1 := hp (u.mid + 1) hi.2.2.2.2.2.1
    have hhi1 := hp (u.hi - 1) hi.2.2.2.2.2.2
    have hhi := hp u.hi u.hi_le_two_pow
    have c1 := cNeq_nonneg hlo.1 hlo.2 hlo1.1 hlo1.2
    have c2 := cNeq_nonneg hm.1 hm.2 hm1.1 hm1.2
    have c3 := cNeq_nonneg hhi1.1 hhi1.2 hhi.1 hhi.2
    rcases hw with ⟨hleaf, _⟩ | hlo_m | hhi_m | ⟨_, _, hmid_m⟩
    · exact absurd h hleaf
    · have := hmod hlo_m.1 hlo_m.2 hlo1.1 hlo1.2; linarith
    · have := hmod' hhi1.1 hhi1.2 hhi_m.1 hhi_m.2; linarith
    · have := hmod hmid_m.1 hmid_m.2 hm1.1 hm1.2; linarith
  · have hleaf := u.leaf_hi h
    have hlo := hp u.lo u.lo_le_two_pow
    have hhi := hp u.hi u.hi_le_two_pow
    rw [← hleaf]
    rcases hw with ⟨_, hval⟩ | hlo_m | hhi_m | ⟨hint, _⟩
    · have : 9 / 16 ≤ cNeq (p u.lo) (p u.hi) := by
        unfold cNeq; nlinarith [hval.1, hval.2]
      linarith
    · have := hmod hlo_m.1 hlo_m.2 hhi.1 hhi.2; linarith
    · have := hmod' hlo.1 hlo.2 hhi_m.1 hhi_m.2; linarith
    · exact absurd hint h

lemma btLocalCatch_cDir_ge_of_win_mono {d : ℕ} {p : ℕ → ℝ}
    (hp : ∀ i ≤ 2 ^ d, 0 ≤ p i ∧ p i ≤ 1)
    (hmono : ∀ i j, i ≤ j → j ≤ 2 ^ d → p i ≤ p j)
    {u : TreeNode d} (hw : btIsWin p u) :
    1 / 16 ≤ btLocalCatch cDir p u := by
  have hmod : ∀ {x y : ℝ}, 1 / 4 ≤ x → x ≤ 3 / 4 → x ≤ y → 3 / 16 ≤ cDir x y := by
    intro x y hx1 hx2 hxy; unfold cDir; nlinarith [sq_nonneg (x - 1 / 2)]
  have hmod' : ∀ {x y : ℝ}, x ≤ y → 1 / 4 ≤ y → y ≤ 3 / 4 → 3 / 16 ≤ cDir x y := by
    intro x y hxy hy1 hy2; unfold cDir; nlinarith [sq_nonneg (y - 1 / 2)]
  unfold btLocalCatch
  split_ifs with h
  · have hi := u.internal_indices h
    have hlo := hp u.lo u.lo_le_two_pow
    have hlo1 := hp (u.lo + 1) hi.2.2.2.2.1
    have hm := hp u.mid (le_trans (Nat.le_of_lt hi.2.1) u.hi_le_two_pow)
    have hm1 := hp (u.mid + 1) hi.2.2.2.2.2.1
    have hhi1 := hp (u.hi - 1) hi.2.2.2.2.2.2
    have hhi := hp u.hi u.hi_le_two_pow
    have c1 := cDir_nonneg hlo.2 hlo1.1
    have c2 := cDir_nonneg hm.2 hm1.1
    have c3 := cDir_nonneg hhi1.2 hhi.1
    rcases hw with ⟨hleaf, _⟩ | hlo_m | hhi_m | ⟨_, _, hmid_m⟩
    · exact absurd h hleaf
    · have := hmod hlo_m.1 hlo_m.2 (hmono u.lo (u.lo + 1) (Nat.le_succ _) hi.2.2.2.2.1); linarith
    · have := hmod' (hmono (u.hi - 1) u.hi (Nat.sub_le _ _) u.hi_le_two_pow) hhi_m.1 hhi_m.2; linarith
    · have := hmod hmid_m.1 hmid_m.2 (hmono u.mid (u.mid + 1) (Nat.le_succ _) hi.2.2.2.2.2.1); linarith
  · have hleaf := u.leaf_hi h
    have hlo := hp u.lo u.lo_le_two_pow
    have hhi := hp u.hi u.hi_le_two_pow
    rw [← hleaf]
    rcases hw with ⟨_, hval⟩ | hlo_m | hhi_m | ⟨hint, _⟩
    · have : 9 / 16 ≤ cDir (p u.lo) (p u.hi) := by
        unfold cDir; nlinarith [hval.1, hval.2]
      linarith
    · have := hmod hlo_m.1 hlo_m.2 (hmono u.lo u.hi u.lo_le_hi u.hi_le_two_pow); linarith
    · have := hmod' (hmono u.lo u.hi u.lo_le_hi u.hi_le_two_pow) hhi_m.1 hhi_m.2; linarith
    · exact absurd hint h

/-! ### Main Theorem 2.4 parts -/

/-- **Theorem 2.4(1) (Strict `O(log N)` Query Budget)**: Over any execution of length `τ < 5d`
(`d ≥ 1`), `P_BT(d; k = 5, T = 5d)` makes at most `75d - 15 < 75d` prover queries. -/
theorem backtracking_query_budget {d τ : ℕ} (hd : 1 ≤ d) (hτ : τ < 5 * d)
    (path : Fin τ → TreeNode d) (passed : Fin τ → Bool) :
    (∑ t : Fin τ, btStepQueries (path t) (passed t)) ≤ 75 * d - 15 ∧
    (∑ t : Fin τ, btStepQueries (path t) (passed t)) < 75 * d := by
  have hstep : ∀ t : Fin τ, btStepQueries (path t) (passed t) ≤ 15 := by
    intro t
    unfold btStepQueries
    split_ifs <;> omega
  have hsum : ∑ t : Fin τ, btStepQueries (path t) (passed t) ≤ 15 * τ := by
    calc ∑ t : Fin τ, btStepQueries (path t) (passed t)
        ≤ ∑ _t : Fin τ, (15 : ℕ) := Finset.sum_le_sum (fun t _ => hstep t)
      _ = 15 * τ := by simp [mul_comm]
  constructor <;> omega

/-- **Theorem 2.4(2) (Universal Disagreement Recovery Without Monotonicity or Margin)**:
For every `d ≥ 1` and every valid prover vector `p` on `{0, ..., 2^d}` with `p 0 = 0, p (2^d) = 1`,
`1 / 84 ≤ btExpectedCatch cNeq d p`. -/
theorem backtracking_universal_disagreement_recovery {d : ℕ} (hd : 1 ≤ d)
    {p : ℕ → ℝ} (hp : IsProverVec (2 ^ d) 0 1 p) :
    1 / 84 ≤ btExpectedCatch cNeq d p := by
  classical
  have hwin := bt_win_fraction_ge hd hp
  have h5d_pos : (0 : ℝ) < (5 * d : ℝ) := by exact_mod_cast (by omega : 0 < 5 * d)
  have hsum_le :
      (1 / 12 : ℝ) * (∑ t ∈ Finset.range (5 * d),
        ∑ u : TreeNode d, if btIsWin p u then btDist d p t u else 0) ≤
      ∑ t ∈ Finset.range (5 * d),
        ∑ u : TreeNode d, btDist d p t u * btLocalCatch cNeq p u := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u _
    have hdu := btDist_nonneg hp.1 t u
    by_cases hw : btIsWin p u
    · simp only [hw, ↓reduceIte]
      have hloc := btLocalCatch_cNeq_ge_of_win hp.1 hw
      nlinarith
    · simp only [hw, ↓reduceIte, mul_zero]
      exact mul_nonneg hdu (btLocalCatch_cNeq_nonneg hp.1 u)
  unfold btExpectedCatch
  have hdiv := div_le_div_of_nonneg_right hsum_le (le_of_lt h5d_pos)
  rw [mul_div_assoc] at hdiv
  linarith

/-- **Theorem 2.4(3a) (Monotone Directed Recovery)**: For every `d ≥ 1` and every monotone
valid prover vector `p` with `p 0 = 0, p (2^d) = 1`, `1 / 112 ≤ btExpectedCatch cDir d p`. -/
theorem backtracking_monotone_directed_recovery {d : ℕ} (hd : 1 ≤ d)
    {p : ℕ → ℝ} (hp : IsProverVec (2 ^ d) 0 1 p)
    (hmono : ∀ i j, i ≤ j → j ≤ 2 ^ d → p i ≤ p j) :
    1 / 112 ≤ btExpectedCatch cDir d p := by
  classical
  have hwin := bt_win_fraction_ge hd hp
  have h5d_pos : (0 : ℝ) < (5 * d : ℝ) := by exact_mod_cast (by omega : 0 < 5 * d)
  have hsum_le :
      (1 / 16 : ℝ) * (∑ t ∈ Finset.range (5 * d),
        ∑ u : TreeNode d, if btIsWin p u then btDist d p t u else 0) ≤
      ∑ t ∈ Finset.range (5 * d),
        ∑ u : TreeNode d, btDist d p t u * btLocalCatch cDir p u := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u _
    have hdu := btDist_nonneg hp.1 t u
    by_cases hw : btIsWin p u
    · simp only [hw, ↓reduceIte]
      have hloc := btLocalCatch_cDir_ge_of_win_mono hp.1 hmono hw
      nlinarith
    · simp only [hw, ↓reduceIte, mul_zero]
      exact mul_nonneg hdu (btLocalCatch_cDir_nonneg hp.1 u)
  unfold btExpectedCatch
  have hdiv := div_le_div_of_nonneg_right hsum_le (le_of_lt h5d_pos)
  rw [mul_div_assoc] at hdiv
  linarith

/-! ### Non-monotone directed counterexample (`d ≥ 3`) -/

/-- Non-monotone counterexample vector on `{0, ..., 2^d}` (`d ≥ 3`, `m = 2^(d - 1)`):
`(0, ..., 0, 1, 1/2, 0, 1, ..., 1)` centered at `m`. -/
noncomputable def btCounterexVec (d i : ℕ) : ℝ :=
  let m := 2 ^ (d - 1)
  if i < m - 1 then 0
  else if i = m - 1 then 1
  else if i = m then 1 / 2
  else if i = m + 1 then 0
  else 1

/-- Reachable nodes of `btCounterexVec d` (`m = 2^(d - 1)`): root, the two spines touching `m`,
and the two absorbing leaves `[m - 2, m - 1]` and `[m + 1, m + 2]`. -/
def btCounterexReach {d : ℕ} (u : TreeNode d) : Prop :=
  let m := 2 ^ (d - 1)
  u.depth.val = 0 ∨
  (1 ≤ u.depth.val ∧ u.depth.val < d ∧ (u.hi = m ∨ u.lo = m)) ∨
  (u.depth.val = d ∧ (u.lo = m - 2 ∨ u.lo = m + 1))

lemma btCounterexReach_parent {d : ℕ} {u : TreeNode d}
    (h1 : 1 ≤ u.depth.val) (h2 : u.depth.val < d)
    (he : u.hi = 2 ^ (d - 1) ∨ u.lo = 2 ^ (d - 1)) :
    btCounterexReach u.parent := by
  by_cases h1eq : u.depth.val = 1
  · left
    rw [u.parent_depth (by omega)]; omega
  · right; left
    have hdep : u.parent.depth.val = u.depth.val - 1 := u.parent_depth (by omega)
    refine ⟨by omega, by omega, ?_⟩
    have hpow : 2 ^ (d - (u.depth.val - 1)) = 2 * 2 ^ (d - u.depth.val) := by
      have : d - (u.depth.val - 1) = (d - u.depth.val) + 1 := by omega
      rw [this, pow_succ]; ring
    have hpar_pos : u.parent.pos.val = u.pos.val / 2 := by
      unfold TreeNode.parent
      rw [dite_eq_right (fun h0 => by omega)]
    rcases he with hhi | hlo
    · left
      unfold TreeNode.hi at hhi ⊢
      rw [hpar_pos, hdep, hpow]
      have hpos1 : (u.pos.val + 1) * 2 ^ (d - u.depth.val) = 2 ^ (u.depth.val - 1) * 2 ^ (d - u.depth.val) := by
        rw [hhi, ← pow_add, show u.depth.val - 1 + (d - u.depth.val) = d - 1 by omega]
      have hpos_eq : u.pos.val + 1 = 2 ^ (u.depth.val - 1) :=
        Nat.eq_of_mul_eq_mul_right (by positivity) hpos1
      have h2even : 2 ^ (u.depth.val - 1) = 2 * 2 ^ (u.depth.val - 2) := by
        have : u.depth.val - 1 = (u.depth.val - 2) + 1 := by omega
        rw [this, pow_succ]; ring
      have hdiv : u.pos.val / 2 + 1 = 2 ^ (u.depth.val - 2) := by omega
      calc (u.pos.val / 2 + 1) * (2 * 2 ^ (d - u.depth.val))
          = (2 * 2 ^ (u.depth.val - 2)) * 2 ^ (d - u.depth.val) := by rw [hdiv]; ring
        _ = 2 ^ (u.depth.val - 1) * 2 ^ (d - u.depth.val) := by rw [← h2even]
        _ = 2 ^ (d - 1) := by rw [← pow_add, show u.depth.val - 1 + (d - u.depth.val) = d - 1 by omega]
    · right
      unfold TreeNode.lo at hlo ⊢
      rw [hpar_pos, hdep, hpow]
      have hpos1 : u.pos.val * 2 ^ (d - u.depth.val) = 2 ^ (u.depth.val - 1) * 2 ^ (d - u.depth.val) := by
        rw [hlo, ← pow_add, show u.depth.val - 1 + (d - u.depth.val) = d - 1 by omega]
      have hpos_eq : u.pos.val = 2 ^ (u.depth.val - 1) :=
        Nat.eq_of_mul_eq_mul_right (by positivity) hpos1
      have h2even : 2 ^ (u.depth.val - 1) = 2 * 2 ^ (u.depth.val - 2) := by
        have : u.depth.val - 1 = (u.depth.val - 2) + 1 := by omega
        rw [this, pow_succ]; ring
      have hdiv : u.pos.val / 2 = 2 ^ (u.depth.val - 2) := by omega
      calc (u.pos.val / 2) * (2 * 2 ^ (d - u.depth.val))
          = (2 * 2 ^ (u.depth.val - 2)) * 2 ^ (d - u.depth.val) := by rw [hdiv]; ring
        _ = 2 ^ (u.depth.val - 1) * 2 ^ (d - u.depth.val) := by rw [← h2even]
        _ = 2 ^ (d - 1) := by rw [← pow_add, show u.depth.val - 1 + (d - u.depth.val) = d - 1 by omega]

lemma btCounterex_isProverVec {d : ℕ} (hd : 3 ≤ d) :
    IsProverVec (2 ^ d) 0 1 (btCounterexVec d) := by
  have hm4 : 4 ≤ 2 ^ (d - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
    calc 2 ^ d = 2 ^ ((d - 1) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (d - 1) := by rw [pow_succ]; ring
  refine ⟨fun i _ => ?_, ?_, ?_⟩
  · unfold btCounterexVec; dsimp only; split_ifs <;> norm_num
  · unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
  · unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl

lemma btCounterex_step_props {d : ℕ} (hd : 3 ≤ d) {u : TreeNode d} (hreach : btCounterexReach u) :
    (∀ v : TreeNode d, ¬ btCounterexReach v → btTrans d (btCounterexVec d) u v = 0) ∧
    (∑ v : TreeNode d, btTrans d (btCounterexVec d) u v * (v.depth.val : ℝ) ^ 2 ≤
      (u.depth.val : ℝ) ^ 2 + 1) ∧
    (u.depth.val + 2 < d → btLocalCatch cDir (btCounterexVec d) u = 0) := by
  set m : ℕ := 2 ^ (d - 1)
  have hm4 : 4 ≤ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2d : 2 ^ d = 2 * m := by
    simp only [m]
    calc 2 ^ d = 2 ^ ((d - 1) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (d - 1) := by rw [pow_succ]; ring
  have hM0 : majProb 3 0 = 0 := majProb_zero (by omega)
  have hM1 : majProb 3 1 = 1 := majProb_one_arg (by omega)
  have hMh : majProb 3 (1 / 2) = 1 / 2 := majProb_half (by omega)
  rcases hreach with hroot0 | ⟨h1, hlt, he⟩ | ⟨hleaf, hlo_eq⟩
  · -- Root (`depth = 0`)
    have hu : u = TreeNode.root d := TreeNode.eq_root_of_depth_zero hroot0
    subst hu
    have hint : (TreeNode.root d).depth.val < d := by simp [TreeNode.root]; omega
    have hlo_val : btCounterexVec d (TreeNode.root d).lo = 0 := by
      rw [TreeNode.root_lo]; unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
    have hhi_val : btCounterexVec d (TreeNode.root d).hi = 1 := by
      rw [TreeNode.root_hi]; unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
    have hmid_val : btCounterexVec d (TreeNode.root d).mid = 1 / 2 := by
      rw [TreeNode.root_mid (by omega)]; unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
    have hL_reach : btCounterexReach ((TreeNode.root d).leftChild hint) := by
      right; left
      have hep := (TreeNode.root d).leftChild_endpoints hint
      refine ⟨by simp [TreeNode.leftChild, TreeNode.root], by simp [TreeNode.leftChild, TreeNode.root]; omega,
        Or.inl (by rw [hep.2.1, TreeNode.root_mid (by omega)])⟩
    have hR_reach : btCounterexReach ((TreeNode.root d).rightChild hint) := by
      right; left
      have hep := (TreeNode.root d).rightChild_endpoints hint
      refine ⟨by simp [TreeNode.rightChild, TreeNode.root], by simp [TreeNode.rightChild, TreeNode.root]; omega,
        Or.inr (by rw [hep.1, TreeNode.root_mid (by omega)])⟩
    refine ⟨fun v hv => ?_, ?_, fun _ => ?_⟩
    · unfold btTrans
      simp only [hint, ↓reduceDIte, hlo_val, hhi_val, hmid_val, hM0, hM1, hMh]
      have hneL : v ≠ (TreeNode.root d).leftChild hint := fun h => hv (h ▸ hL_reach)
      have hneR : v ≠ (TreeNode.root d).rightChild hint := fun h => hv (h ▸ hR_reach)
      simp [hneL, hneR]
    · rw [btTrans_expect_internal _ _ hint]
      simp only [hlo_val, hhi_val, hmid_val, hM0, hM1, hMh, TreeNode.root_parent]
      dsimp only [TreeNode.root, TreeNode.leftChild, TreeNode.rightChild]
      norm_num
    · unfold btLocalCatch
      simp only [hint, ↓reduceIte, TreeNode.root_lo, TreeNode.root_hi]
      rw [TreeNode.root_mid (by omega)]
      have hp0 : btCounterexVec d 0 = 0 := by unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
      have hp1 : btCounterexVec d 1 = 0 := by unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
      have hpm : btCounterexVec d m = 1 / 2 := by unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
      have hpm1 : btCounterexVec d (m + 1) = 0 := by unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
      have hp2m1 : btCounterexVec d (2 ^ d - 1) = 1 := by
        rw [h2d]; unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
      have hp2m : btCounterexVec d (2 ^ d) = 1 := by
        rw [h2d]; unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
      rw [hp0, hp1, show 2 ^ (d - 1) = m from rfl, hpm, hpm1, hp2m1, hp2m]
      unfold cDir; norm_num
  · -- Internal spine node (`1 ≤ depth < d`, `u.hi = m ∨ u.lo = m`)
    have hpar_reach := btCounterexReach_parent h1 hlt he
    have hpar_dep : u.parent.depth.val = u.depth.val - 1 := u.parent_depth (by omega)
    have hwidth : 2 ≤ 2 ^ (d - u.depth.val) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (d - u.depth.val) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmid_eq := u.internal_mid_eq hlt
    rcases he with hhi_m | hlo_m
    · -- Left spine: `u.hi = m`, `u.lo = m - 2^(d - depth) ≤ m - 2`
      have hlo_le : u.lo + 2 ≤ m := by have := u.hi_eq_lo_add; omega
      have hlo_val : btCounterexVec d u.lo = 0 := by
        unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
      have hhi_val : btCounterexVec d u.hi = 1 / 2 := by
        rw [hhi_m]; unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
      by_cases hpen : u.depth.val + 1 = d
      · -- Penultimate left-spine node `[m - 2, m]`: `mid = m - 1`, `p mid = 1`
        have hmid_m1 : u.mid = m - 1 := by
          have : d - (u.depth.val + 1) = 0 := by omega
          rw [this, pow_zero] at hmid_eq; omega
        have hmid_val : btCounterexVec d u.mid = 1 := by
          rw [hmid_m1]; unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
        have hL_reach : btCounterexReach (u.leftChild hlt) := by
          right; right
          have hep := u.leftChild_endpoints hlt
          have hlo_m2 : u.lo = m - 2 := by
            have h1' : d - u.depth.val = 1 := by omega
            have hadd := u.hi_eq_lo_add
            rw [h1', pow_one] at hadd
            omega
          exact ⟨by simp [TreeNode.leftChild]; omega, Or.inl (by rw [hep.1, hlo_m2])⟩
        refine ⟨fun v hv => ?_, ?_, fun hdeep => by omega⟩
        · unfold btTrans
          simp only [hlt, ↓reduceDIte, hlo_val, hhi_val, hmid_val, hM0, hM1, hMh]
          have hneP : v ≠ u.parent := fun h => hv (h ▸ hpar_reach)
          have hneL : v ≠ u.leftChild hlt := fun h => hv (h ▸ hL_reach)
          simp [hneP, hneL]
        · rw [btTrans_expect_internal _ _ hlt]
          simp only [hlo_val, hhi_val, hmid_val, hM0, hM1, hMh, hpar_dep, TreeNode.leftChild]
          have hcast : ((u.depth.val - 1 : ℕ) : ℝ) = (u.depth.val : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hcast]; push_cast; linarith
      · -- Higher left-spine node (`depth + 1 < d`): `mid ≤ m - 2`, `p mid = 0`
        have hhalf_ge : 2 ≤ 2 ^ (d - (u.depth.val + 1)) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (d - (u.depth.val + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hmid_le : u.mid + 2 ≤ m := by omega
        have hmid_val : btCounterexVec d u.mid = 0 := by
          unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
        have hR_reach : btCounterexReach (u.rightChild hlt) := by
          right; left
          have hep := u.rightChild_endpoints hlt
          exact ⟨by simp [TreeNode.rightChild], by simp [TreeNode.rightChild]; omega,
            Or.inl (by rw [hep.2.1, hhi_m])⟩
        refine ⟨fun v hv => ?_, ?_, fun hdeep => ?_⟩
        · unfold btTrans
          simp only [hlt, ↓reduceDIte, hlo_val, hhi_val, hmid_val, hM0, hMh]
          have hneP : v ≠ u.parent := fun h => hv (h ▸ hpar_reach)
          have hneR : v ≠ u.rightChild hlt := fun h => hv (h ▸ hR_reach)
          simp [hneP, hneR]
        · rw [btTrans_expect_internal _ _ hlt]
          simp only [hlo_val, hhi_val, hmid_val, hM0, hMh, hpar_dep, TreeNode.rightChild]
          have hcast : ((u.depth.val - 1 : ℕ) : ℝ) = (u.depth.val : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hcast]; push_cast; linarith
        · -- `depth + 2 < d`, so `2^(d - (depth + 1)) ≥ 4`, hence `lo + 1 < mid + 1 < m - 1`
          have hhalf4 : 4 ≤ 2 ^ (d - (u.depth.val + 1)) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (d - (u.depth.val + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
          unfold btLocalCatch
          simp only [hlt, ↓reduceIte, hhi_m]
          have hp_lo : btCounterexVec d u.lo = 0 := hlo_val
          have hp_lo1 : btCounterexVec d (u.lo + 1) = 0 := by
            unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
          have hp_mid : btCounterexVec d u.mid = 0 := hmid_val
          have hp_mid1 : btCounterexVec d (u.mid + 1) = 0 := by
            unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
          have hp_m1 : btCounterexVec d (m - 1) = 1 := by
            unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
          have hp_m : btCounterexVec d m = 1 / 2 := by
            unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
          rw [hp_lo, hp_lo1, hp_mid, hp_mid1, hp_m1, hp_m]
          unfold cDir; norm_num
    · -- Right spine: `u.lo = m`, `u.hi = m + 2^(d - depth) ≥ m + 2`
      have hhi_ge : m + 2 ≤ u.hi := by have := u.hi_eq_lo_add; omega
      have hlo_val : btCounterexVec d u.lo = 1 / 2 := by
        rw [hlo_m]; unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
      have hhi_val : btCounterexVec d u.hi = 1 := by
        unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
      by_cases hpen : u.depth.val + 1 = d
      · -- Penultimate right-spine node `[m, m + 2]`: `mid = m + 1`, `p mid = 0`
        have hmid_m1 : u.mid = m + 1 := by
          have : d - (u.depth.val + 1) = 0 := by omega
          rw [this, pow_zero] at hmid_eq; omega
        have hmid_val : btCounterexVec d u.mid = 0 := by
          rw [hmid_m1]; unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
        have hR_reach : btCounterexReach (u.rightChild hlt) := by
          right; right
          have hep := u.rightChild_endpoints hlt
          exact ⟨by simp [TreeNode.rightChild]; omega, Or.inr (by rw [hep.1, hmid_m1])⟩
        refine ⟨fun v hv => ?_, ?_, fun hdeep => by omega⟩
        · unfold btTrans
          simp only [hlt, ↓reduceDIte, hlo_val, hhi_val, hmid_val, hM0, hM1, hMh]
          have hneP : v ≠ u.parent := fun h => hv (h ▸ hpar_reach)
          have hneR : v ≠ u.rightChild hlt := fun h => hv (h ▸ hR_reach)
          simp [hneP, hneR]
        · rw [btTrans_expect_internal _ _ hlt]
          simp only [hlo_val, hhi_val, hmid_val, hM0, hM1, hMh, hpar_dep, TreeNode.rightChild]
          have hcast : ((u.depth.val - 1 : ℕ) : ℝ) = (u.depth.val : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hcast]; push_cast; linarith
      · -- Higher right-spine node (`depth + 1 < d`): `mid ≥ m + 2`, `p mid = 1`
        have hhalf_ge : 2 ≤ 2 ^ (d - (u.depth.val + 1)) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (d - (u.depth.val + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hmid_ge : m + 2 ≤ u.mid := by omega
        have hmid_val : btCounterexVec d u.mid = 1 := by
          unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
        have hL_reach : btCounterexReach (u.leftChild hlt) := by
          right; left
          have hep := u.leftChild_endpoints hlt
          exact ⟨by simp [TreeNode.leftChild], by simp [TreeNode.leftChild]; omega,
            Or.inr (by rw [hep.1, hlo_m])⟩
        refine ⟨fun v hv => ?_, ?_, fun hdeep => ?_⟩
        · unfold btTrans
          simp only [hlt, ↓reduceDIte, hlo_val, hhi_val, hmid_val, hM1, hMh]
          have hneP : v ≠ u.parent := fun h => hv (h ▸ hpar_reach)
          have hneL : v ≠ u.leftChild hlt := fun h => hv (h ▸ hL_reach)
          simp [hneP, hneL]
        · rw [btTrans_expect_internal _ _ hlt]
          simp only [hlo_val, hhi_val, hmid_val, hM1, hMh, hpar_dep, TreeNode.leftChild]
          have hcast : ((u.depth.val - 1 : ℕ) : ℝ) = (u.depth.val : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hcast]; push_cast; linarith
        · unfold btLocalCatch
          simp only [hlt, ↓reduceIte, hlo_m]
          have hp_m : btCounterexVec d m = 1 / 2 := by
            unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
          have hp_m1 : btCounterexVec d (m + 1) = 0 := by
            unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
          have hp_mid : btCounterexVec d u.mid = 1 := hmid_val
          have hp_mid1 : btCounterexVec d (u.mid + 1) = 1 := by
            unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
          have hp_hi1 : btCounterexVec d (u.hi - 1) = 1 := by
            unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
          have hp_hi : btCounterexVec d u.hi = 1 := hhi_val
          rw [hp_m, hp_m1, hp_mid, hp_mid1, hp_hi1, hp_hi]
          unfold cDir; norm_num
  · -- Absorbing leaves `[m - 2, m - 1]` and `[m + 1, m + 2]`
    have hnotlt : ¬ u.depth.val < d := by omega
    have hhi_eq : u.hi = u.lo + 1 := u.leaf_hi hnotlt
    have hlo_val : btCounterexVec d u.lo = 0 := by
      rcases hlo_eq with h1 | h1 <;> (rw [h1]; unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl)
    have hhi_val : btCounterexVec d u.hi = 1 := by
      rw [hhi_eq]
      rcases hlo_eq with h1 | h1 <;> (rw [h1]; unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl)
    have hu_reach : btCounterexReach u := Or.inr (Or.inr ⟨hleaf, hlo_eq⟩)
    refine ⟨fun v hv => ?_, ?_, fun hdeep => by omega⟩
    · unfold btTrans
      simp only [hnotlt, ↓reduceDIte, hlo_val, hhi_val, hM0, hM1]
      have hne : v ≠ u := fun h => hv (h ▸ hu_reach)
      simp [hne]
    · rw [btTrans_expect_leaf _ _ hnotlt]
      simp only [hlo_val, hhi_val, hM0, hM1]
      linarith

/-- **Theorem 2.4(3b) (Non-Monotone Directed Counterexample & Global `O(1/d) → 0` Decay)**:
Existentially certifies that there exists a family `f : ℕ → ℕ → ℝ` of non-monotone valid
prover vectors — witnessed in this Solution proof by the explicit family `btCounterexVec d` —
such that for every `d ≥ 3`, `IsProverVec (2^d) 0 1 (f d)` with `f d (2^(d - 1)) = 1 / 2`
(making the root a Valid Gold node), yet `btLocalCatch cDir (f d) (TreeNode.root d) = 0`
and `btExpectedCatch cDir d (f d) ≤ (5 * d - 1) / (2 * (d - 2)^2)`, which converges to `0`
as `d → ∞`. (The compared statement in `Challenge.lean` is existential in `f` and does not
name `btCounterexVec`.) -/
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
  have hmain : ∀ d : ℕ, 3 ≤ d →
      IsProverVec (2 ^ d) 0 1 (btCounterexVec d) ∧
      ¬ (∀ i j, i ≤ j → j ≤ 2 ^ d → btCounterexVec d i ≤ btCounterexVec d j) ∧
      btCounterexVec d (2 ^ (d - 1)) = 1 / 2 ∧
      btLocalCatch cDir (btCounterexVec d) (TreeNode.root d) = 0 ∧
      btExpectedCatch cDir d (btCounterexVec d) ≤
        (5 * (d : ℝ) - 1) / (2 * ((d : ℝ) - 2) ^ 2) := by
    intro d hd
    have hp := btCounterex_isProverVec hd
    have hm4 : 4 ≤ 2 ^ (d - 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmid : btCounterexVec d (2 ^ (d - 1)) = 1 / 2 := by
      unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
    have hmid1 : btCounterexVec d (2 ^ (d - 1) + 1) = 0 := by
      unfold btCounterexVec; dsimp only; split_ifs <;> first | omega | rfl
    have hnonmono : ¬ (∀ i j, i ≤ j → j ≤ 2 ^ d → btCounterexVec d i ≤ btCounterexVec d j) := by
      intro hmono
      have h2pow : 2 ^ d = 2 * 2 ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
      have hle := hmono (2 ^ (d - 1)) (2 ^ (d - 1) + 1) (Nat.le_succ _) (by omega)
      rw [hmid, hmid1] at hle
      norm_num at hle
    have hroot_reach : btCounterexReach (TreeNode.root d) := Or.inl rfl
    have hroot_zero : btLocalCatch cDir (btCounterexVec d) (TreeNode.root d) = 0 :=
      (btCounterex_step_props hd hroot_reach).2.2 (by simp [TreeNode.root]; omega)
    have hsupp : ∀ t : ℕ, ∀ u : TreeNode d, ¬ btCounterexReach u →
        btDist d (btCounterexVec d) t u = 0 := by
      intro t
      induction t with
      | zero =>
        intro u hu
        unfold btDist
        have hne : u ≠ TreeNode.root d := fun h => hu (h ▸ hroot_reach)
        simp [hne]
      | succ t ih =>
        intro v hv
        unfold btDist
        apply Finset.sum_eq_zero
        intro u _
        by_cases hu : btCounterexReach u
        · rw [(btCounterex_step_props hd hu).1 v hv, mul_zero]
        · rw [ih u hu, zero_mul]
    have hdepth_sq : ∀ t : ℕ,
        ∑ u : TreeNode d, btDist d (btCounterexVec d) t u * (u.depth.val : ℝ) ^ 2 ≤ (t : ℝ) := by
      intro t
      induction t with
      | zero =>
        simp only [btDist, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        simp [TreeNode.root]
      | succ t ih =>
        rw [btDist_expect_succ]
        have hle : ∑ u : TreeNode d, btDist d (btCounterexVec d) t u *
            ∑ v : TreeNode d, btTrans d (btCounterexVec d) u v * (v.depth.val : ℝ) ^ 2 ≤
            ∑ u : TreeNode d, btDist d (btCounterexVec d) t u * ((u.depth.val : ℝ) ^ 2 + 1) := by
          apply Finset.sum_le_sum
          intro u _
          by_cases hu : btCounterexReach u
          · exact mul_le_mul_of_nonneg_left (btCounterex_step_props hd hu).2.1
              (btDist_nonneg hp.1 t u)
          · rw [hsupp t u hu, zero_mul, zero_mul]
        have hrhs : ∑ u : TreeNode d, btDist d (btCounterexVec d) t u * ((u.depth.val : ℝ) ^ 2 + 1) =
            (∑ u : TreeNode d, btDist d (btCounterexVec d) t u * (u.depth.val : ℝ) ^ 2) + 1 := by
          simp_rw [mul_add, mul_one]
          rw [Finset.sum_add_distrib, btDist_sum_eq_one]
        push_cast
        linarith
    have hlocal_le1 : ∀ u : TreeNode d, btLocalCatch cDir (btCounterexVec d) u ≤ 1 := by
      intro u
      unfold btLocalCatch
      split_ifs with h
      · have hi := u.internal_indices h
        have hlo := hp.1 u.lo u.lo_le_two_pow
        have hlo1 := hp.1 (u.lo + 1) hi.2.2.2.2.1
        have hm := hp.1 u.mid (le_trans (Nat.le_of_lt hi.2.1) u.hi_le_two_pow)
        have hm1 := hp.1 (u.mid + 1) hi.2.2.2.2.2.1
        have hhi1 := hp.1 (u.hi - 1) hi.2.2.2.2.2.2
        have hhi := hp.1 u.hi u.hi_le_two_pow
        have c1 := cDir_le_one hlo.1 hlo.2 hlo1.1 hlo1.2
        have c2 := cDir_le_one hm.1 hm.2 hm1.1 hm1.2
        have c3 := cDir_le_one hhi1.1 hhi1.2 hhi.1 hhi.2
        linarith
      · have hlo := hp.1 u.lo u.lo_le_two_pow
        have hlo1 := hp.1 (u.lo + 1) (by rw [← u.leaf_hi h]; exact u.hi_le_two_pow)
        exact cDir_le_one hlo.1 hlo.2 hlo1.1 hlo1.2
    have hd2_pos : (0 : ℝ) < ((d : ℝ) - 2) ^ 2 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    have hstep_catch : ∀ t : ℕ,
        ∑ u : TreeNode d, btDist d (btCounterexVec d) t u * btLocalCatch cDir (btCounterexVec d) u ≤
          (t : ℝ) / ((d : ℝ) - 2) ^ 2 := by
      intro t
      rw [le_div_iff₀ hd2_pos]
      have hmul : (∑ u : TreeNode d, btDist d (btCounterexVec d) t u *
          btLocalCatch cDir (btCounterexVec d) u) * ((d : ℝ) - 2) ^ 2 ≤
          ∑ u : TreeNode d, btDist d (btCounterexVec d) t u * (u.depth.val : ℝ) ^ 2 := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro u _
        by_cases hu : btCounterexReach u
        · by_cases hdeep : u.depth.val + 2 < d
          · rw [(btCounterex_step_props hd hu).2.2 hdeep, mul_zero, zero_mul]
            exact mul_nonneg (btDist_nonneg hp.1 t u) (sq_nonneg _)
          · have hge : (d : ℝ) - 2 ≤ (u.depth.val : ℝ) := by
              have : d ≤ u.depth.val + 2 := by omega
              have hcast : (d : ℝ) ≤ (u.depth.val : ℝ) + 2 := by exact_mod_cast this
              linarith
            have hsq : ((d : ℝ) - 2) ^ 2 ≤ (u.depth.val : ℝ) ^ 2 := by
              have hd2_nn : 0 ≤ (d : ℝ) - 2 := by
                have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                linarith
              exact pow_le_pow_left₀ hd2_nn hge 2
            have hdu := btDist_nonneg hp.1 t u
            have hloc := hlocal_le1 u
            calc btDist d (btCounterexVec d) t u * btLocalCatch cDir (btCounterexVec d) u *
                  ((d : ℝ) - 2) ^ 2
                ≤ btDist d (btCounterexVec d) t u * 1 * ((d : ℝ) - 2) ^ 2 := by
                  have h1' := mul_le_mul_of_nonneg_left hloc hdu
                  exact mul_le_mul_of_nonneg_right h1' (le_of_lt hd2_pos)
              _ = btDist d (btCounterexVec d) t u * ((d : ℝ) - 2) ^ 2 := by ring
              _ ≤ btDist d (btCounterexVec d) t u * (u.depth.val : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_left hsq hdu
        · rw [hsupp t u hu, zero_mul, zero_mul, zero_mul]
      exact le_trans hmul (hdepth_sq t)
    have hsum_t : ∑ t ∈ Finset.range (5 * d), (t : ℝ) =
        (5 * (d : ℝ)) * (5 * (d : ℝ) - 1) / 2 := by
      have hnat : ∀ n : ℕ, (∑ t ∈ Finset.range n, (t : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
      rw [hnat (5 * d)]
      push_cast; ring
    have hcatch_ub : btExpectedCatch cDir d (btCounterexVec d) ≤
        (5 * (d : ℝ) - 1) / (2 * ((d : ℝ) - 2) ^ 2) := by
      unfold btExpectedCatch
      have h5d_pos : (0 : ℝ) < (5 * (d : ℝ)) := by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      calc (∑ t ∈ Finset.range (5 * d),
              ∑ u : TreeNode d, btDist d (btCounterexVec d) t u * btLocalCatch cDir (btCounterexVec d) u) /
            (5 * (d : ℝ))
          ≤ (∑ t ∈ Finset.range (5 * d), (t : ℝ) / ((d : ℝ) - 2) ^ 2) / (5 * (d : ℝ)) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum (fun t _ => hstep_catch t)) (le_of_lt h5d_pos)
        _ = ((∑ t ∈ Finset.range (5 * d), (t : ℝ)) / ((d : ℝ) - 2) ^ 2) / (5 * (d : ℝ)) := by
            congr 1
            simp_rw [div_eq_mul_inv]
            rw [← Finset.sum_mul]
        _ = (5 * (d : ℝ) - 1) / (2 * ((d : ℝ) - 2) ^ 2) := by
            rw [hsum_t]
            field_simp
    exact ⟨hp, hnonmono, hmid, hroot_zero, hcatch_ub⟩
  refine ⟨btCounterexVec, hmain, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (10 / ε + 4)
  refine ⟨max 4 N, fun d hd => ?_⟩
  have hd4 : 4 ≤ d := le_trans (le_max_left 4 N) hd
  have hd3 : 3 ≤ d := by omega
  have hdN : N ≤ d := le_trans (le_max_right 4 N) hd
  have hcur := hmain d hd3
  have hnn : 0 ≤ btExpectedCatch cDir d (btCounterexVec d) := by
    unfold btExpectedCatch
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg; intro t _
    apply Finset.sum_nonneg; intro u _
    exact mul_nonneg (btDist_nonneg hcur.1.1 t u) (btLocalCatch_cDir_nonneg hcur.1.1 u)
  have hd_gt : 10 / ε + 4 < (d : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hdN)
  have hub_lt : (5 * (d : ℝ) - 1) / (2 * ((d : ℝ) - 2) ^ 2) < ε := by
    have hd4' : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
    have hd2_pos : 0 < (d : ℝ) - 2 := by linarith
    have hden_pos : 0 < 2 * ((d : ℝ) - 2) ^ 2 := by positivity
    rw [div_lt_iff₀ hden_pos]
    have h1 : 10 / ε < (d : ℝ) - 4 := by linarith
    have h2 : 10 < ((d : ℝ) - 4) * ε := (div_lt_iff₀ hε).mp h1
    have h3 : (d : ℝ) ≤ 2 * ((d : ℝ) - 2) := by linarith
    have h4 : 5 * (d : ℝ) - 1 < 10 * ((d : ℝ) - 2) := by linarith
    have h5 : 10 * ((d : ℝ) - 2) < ((d : ℝ) - 4) * ε * ((d : ℝ) - 2) := by nlinarith
    have h6 : ((d : ℝ) - 4) * ((d : ℝ) - 2) ≤ 2 * ((d : ℝ) - 2) ^ 2 := by nlinarith
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact lt_of_le_of_lt hcur.2.2.2.2 hub_lt

end CrossExamDebateCollapse
