/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CrossExamDebateCollapse.Majority
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bellman Radon Lower Bound and Exact Small-Depth Minimax Values (`CrossExamDebateCollapse.BellmanCollapse`)

Proves:
- Basic properties of `cDir`, `cNeq`, `evalBS`, and `minimaxBS`;
- Two-term Radon inequality via convexity of `t ↦ t ^ (1 + 1 / r)`;
- Theorem 2.1(2) (`evalBS_radon_lower_bound`): Bellman Radon lower bound for arbitrary
  `(a, b) ∈ [0, 1) × (0, 1]` and uniform `(1 / 16) * d ^ (-1 / r)` lower bound at `(0, 1)`;
- Theorem 2.1(3) (`exact_small_depth_values`): exact `k = 1` minimax values `V_1 = V_1^→ = 1/2`,
  `V_2^→ = 1/3`, and global unrestricted `V_2 = 3/7` with exact attainment and uniqueness of the
  two minimizing vectors `(0, 0, 2/7, 3/5, 1)` and `(0, 2/5, 5/7, 1, 1)`.
-/

@[expose] public section

namespace CrossExamDebateCollapse

lemma cDir_nonneg {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) : 0 ≤ cDir a b := by
  unfold cDir; nlinarith

lemma cDir_le_one {a b : ℝ} (ha0 : 0 ≤ a) (_ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    cDir a b ≤ 1 := by
  unfold cDir; nlinarith

lemma cDir_le_cNeq {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1) : cDir a b ≤ cNeq a b := by
  unfold cDir cNeq; nlinarith

lemma cNeq_nonneg {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ cNeq a b := by
  unfold cNeq; nlinarith

lemma cNeq_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    cNeq a b ≤ 1 := by
  unfold cNeq; nlinarith

lemma evalBS_congr (cost : ℝ → ℝ → ℝ) (r d lo : ℕ) {p q : ℕ → ℝ}
    (h : ∀ i ≤ 2 ^ d, p (lo + i) = q (lo + i)) :
    evalBS cost r d lo p = evalBS cost r d lo q := by
  induction d generalizing lo with
  | zero =>
    simp only [evalBS]
    have h0 := h 0 (by simp)
    have h1 := h 1 (by simp)
    simp only [add_zero] at h0
    rw [h0, h1]
  | succ d ih =>
    simp only [evalBS]
    have hm : p (lo + 2 ^ d) = q (lo + 2 ^ d) := h (2 ^ d) (by
      rw [pow_succ]; omega)
    rw [hm]
    congr 1
    · congr 1
      apply ih
      intro i hi
      exact h i (by rw [pow_succ]; omega)
    · congr 1
      apply ih
      intro i hi
      rw [add_assoc]
      exact h (2 ^ d + i) (by rw [pow_succ]; omega)

lemma evalBS_nonneg_cDir {r d lo : ℕ} (hr : 1 ≤ r) {p : ℕ → ℝ}
    (hp : ∀ i ≤ 2 ^ d, 0 ≤ p (lo + i) ∧ p (lo + i) ≤ 1) :
    0 ≤ evalBS cDir r d lo p := by
  induction d generalizing lo with
  | zero =>
    simp only [evalBS]
    have h0 := hp 0 (by simp)
    have h1 := hp 1 (by simp)
    simp only [add_zero] at h0
    exact cDir_nonneg h0.2 h1.1
  | succ d ih =>
    simp only [evalBS]
    have hm := hp (2 ^ d) (by rw [pow_succ]; omega)
    have hw0 : 0 ≤ majProb r (p (lo + 2 ^ d)) := majProb_nonneg hm.1 hm.2
    have hw1 : majProb r (p (lo + 2 ^ d)) ≤ 1 := majProb_le_one hr hm.1 hm.2
    have hL : 0 ≤ evalBS cDir r d lo p := ih (fun i hi => hp i (by rw [pow_succ]; omega))
    have hR : 0 ≤ evalBS cDir r d (lo + 2 ^ d) p :=
      ih (fun i hi => by rw [add_assoc]; exact hp (2 ^ d + i) (by rw [pow_succ]; omega))
    nlinarith

lemma evalBS_cDir_le_cNeq {r d lo : ℕ} (hr : 1 ≤ r) {p : ℕ → ℝ}
    (hp : ∀ i ≤ 2 ^ d, 0 ≤ p (lo + i) ∧ p (lo + i) ≤ 1) :
    evalBS cDir r d lo p ≤ evalBS cNeq r d lo p := by
  induction d generalizing lo with
  | zero =>
    simp only [evalBS]
    have h0 := hp 0 (by simp)
    have h1 := hp 1 (by simp)
    simp only [add_zero] at h0
    exact cDir_le_cNeq h0.1 h1.2
  | succ d ih =>
    simp only [evalBS]
    have hm := hp (2 ^ d) (by rw [pow_succ]; omega)
    have hw0 : 0 ≤ majProb r (p (lo + 2 ^ d)) := majProb_nonneg hm.1 hm.2
    have hw1 : majProb r (p (lo + 2 ^ d)) ≤ 1 := majProb_le_one hr hm.1 hm.2
    have hL := ih (lo := lo) (fun i hi => hp i (by rw [pow_succ]; omega))
    have hR := ih (lo := lo + 2 ^ d)
      (fun i hi => by rw [add_assoc]; exact hp (2 ^ d + i) (by rw [pow_succ]; omega))
    nlinarith

lemma evalBS_nonneg_cNeq {r d lo : ℕ} (hr : 1 ≤ r) {p : ℕ → ℝ}
    (hp : ∀ i ≤ 2 ^ d, 0 ≤ p (lo + i) ∧ p (lo + i) ≤ 1) :
    0 ≤ evalBS cNeq r d lo p :=
  le_trans (evalBS_nonneg_cDir hr hp) (evalBS_cDir_le_cNeq hr hp)

lemma evalBS_le_one_cDir {r d lo : ℕ} (hr : 1 ≤ r) {p : ℕ → ℝ}
    (hp : ∀ i ≤ 2 ^ d, 0 ≤ p (lo + i) ∧ p (lo + i) ≤ 1) :
    evalBS cDir r d lo p ≤ 1 := by
  induction d generalizing lo with
  | zero =>
    simp only [evalBS]
    have h0 := hp 0 (by simp)
    have h1 := hp 1 (by simp)
    simp only [add_zero] at h0
    exact cDir_le_one h0.1 h0.2 h1.1 h1.2
  | succ d ih =>
    simp only [evalBS]
    have hm := hp (2 ^ d) (by rw [pow_succ]; omega)
    have hw0 : 0 ≤ majProb r (p (lo + 2 ^ d)) := majProb_nonneg hm.1 hm.2
    have hw1 : majProb r (p (lo + 2 ^ d)) ≤ 1 := majProb_le_one hr hm.1 hm.2
    have hL := ih (lo := lo) (fun i hi => hp i (by rw [pow_succ]; omega))
    have hR := ih (lo := lo + 2 ^ d)
      (fun i hi => by rw [add_assoc]; exact hp (2 ^ d + i) (by rw [pow_succ]; omega))
    nlinarith

lemma proverVec_exists (d : ℕ) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∃ p : ℕ → ℝ, IsProverVec (2 ^ d) a b p := by
  refine ⟨fun i => if i = 0 then a else b, ?_, ?_, ?_⟩
  · intro i _
    by_cases hi : i = 0
    · simp [hi, ha0, ha1]
    · simp [hi, hb0, hb1]
  · simp
  · simp

lemma minimaxBS_le_cDir {r d : ℕ} (hr : 1 ≤ r) {a b : ℝ} {p : ℕ → ℝ}
    (hp : IsProverVec (2 ^ d) a b p) :
    minimaxBS cDir r d a b ≤ evalBS cDir r d 0 p := by
  unfold minimaxBS
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro v ⟨q, hq, rfl⟩
    exact evalBS_nonneg_cDir hr (fun i hi => by simpa using hq.1 i hi)
  · exact ⟨p, hp, rfl⟩

lemma minimaxBS_le_cNeq {r d : ℕ} (hr : 1 ≤ r) {a b : ℝ} {p : ℕ → ℝ}
    (hp : IsProverVec (2 ^ d) a b p) :
    minimaxBS cNeq r d a b ≤ evalBS cNeq r d 0 p := by
  unfold minimaxBS
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro v ⟨q, hq, rfl⟩
    exact evalBS_nonneg_cNeq hr (fun i hi => by simpa using hq.1 i hi)
  · exact ⟨p, hp, rfl⟩

lemma le_minimaxBS {cost : ℝ → ℝ → ℝ} {r d : ℕ} {a b L : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hL : ∀ p : ℕ → ℝ, IsProverVec (2 ^ d) a b p → L ≤ evalBS cost r d 0 p) :
    L ≤ minimaxBS cost r d a b := by
  unfold minimaxBS
  apply le_csInf
  · obtain ⟨p, hp⟩ := proverVec_exists d ha0 ha1 hb0 hb1
    exact ⟨evalBS cost r d 0 p, p, hp, rfl⟩
  · rintro v ⟨p, hp, rfl⟩
    exact hL p hp

lemma minimaxBS_cDir_le_cNeq {r d : ℕ} (hr : 1 ≤ r) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    minimaxBS cDir r d a b ≤ minimaxBS cNeq r d a b := by
  apply le_minimaxBS ha0 ha1 hb0 hb1
  intro p hp
  exact le_trans (minimaxBS_le_cDir hr hp)
    (evalBS_cDir_le_cNeq hr (fun i hi => by simpa using hp.1 i hi))

/-- Two-term Radon inequality: for `r ≥ 1`, `s₁, s₂ ≥ 0` with `s₁ + s₂ = 1`, and `y₁, y₂ > 0`,
`(y₁ + y₂)^(-1/r) ≤ s₁ * (s₁ / y₁)^(1/r) + s₂ * (s₂ / y₂)^(1/r)`. -/
lemma radon_two_term {r : ℕ} (hr : 1 ≤ r) {s₁ s₂ y₁ y₂ : ℝ}
    (hs1 : 0 ≤ s₁) (hs2 : 0 ≤ s₂) (hsum : s₁ + s₂ = 1)
    (hy1 : 0 < y₁) (hy2 : 0 < y₂) :
    (y₁ + y₂) ^ (-(1 / (r : ℝ))) ≤
      s₁ * (s₁ / y₁) ^ (1 / (r : ℝ)) + s₂ * (s₂ / y₂) ^ (1 / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  set p : ℝ := 1 + 1 / (r : ℝ)
  have hp1 : (1 : ℝ) ≤ p := by
    have : 0 < 1 / (r : ℝ) := by positivity
    linarith
  have hY : 0 < y₁ + y₂ := by linarith
  set Y : ℝ := y₁ + y₂
  have hconv := (convexOn_rpow hp1).2
    (Set.mem_Ici.mpr (by positivity : 0 ≤ s₁ / y₁))
    (Set.mem_Ici.mpr (by positivity : 0 ≤ s₂ / y₂))
    (show 0 ≤ y₁ / Y by positivity)
    (show 0 ≤ y₂ / Y by positivity)
    (show y₁ / Y + y₂ / Y = 1 by field_simp; ring)
  simp only [smul_eq_mul] at hconv
  have hcomb : y₁ / Y * (s₁ / y₁) + y₂ / Y * (s₂ / y₂) = Y⁻¹ := by
    field_simp
    linarith
  rw [hcomb] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (le_of_lt hY)
  have hLHS : Y * Y⁻¹ ^ p = Y ^ (-(1 / (r : ℝ))) := by
    rw [Real.inv_rpow (le_of_lt hY), ← Real.rpow_neg (le_of_lt hY)]
    conv_lhs => arg 1; rw [← Real.rpow_one Y]
    rw [← Real.rpow_add hY]
    congr 1
    simp only [p]
    ring
  have hterm : ∀ {s y : ℝ}, 0 ≤ s → 0 < y →
      y * (s / y) ^ p = s * (s / y) ^ (1 / (r : ℝ)) := by
    intro s y hs hy
    by_cases hs0 : s = 0
    · subst hs0
      have hp_ne : p ≠ 0 := by linarith
      simp [Real.zero_rpow hp_ne]
    · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have hsy : 0 < s / y := div_pos hs_pos hy
      rw [show p = 1 + 1 / (r : ℝ) from rfl, Real.rpow_add hsy, Real.rpow_one]
      field_simp
  have hRHS : Y * (y₁ / Y * (s₁ / y₁) ^ p + y₂ / Y * (s₂ / y₂) ^ p) =
      s₁ * (s₁ / y₁) ^ (1 / (r : ℝ)) + s₂ * (s₂ / y₂) ^ (1 / (r : ℝ)) := by
    have h1 : Y * (y₁ / Y * (s₁ / y₁) ^ p + y₂ / Y * (s₂ / y₂) ^ p) =
        y₁ * (s₁ / y₁) ^ p + y₂ * (s₂ / y₂) ^ p := by
      field_simp
    rw [h1, hterm hs1 hy1, hterm hs2 hy2]
  linarith

lemma choose_central_odd_pos {r : ℕ} (hr : 1 ≤ r) :
    1 ≤ Nat.choose (2 * r - 1) r :=
  Nat.choose_pos (by omega)

lemma choose_central_odd_le_four_pow {r : ℕ} (hr : 1 ≤ r) :
    Nat.choose (2 * r - 1) r ≤ 4 ^ (r - 1) := by
  have hsym : (2 * r - 1).choose (r - 1) = (2 * r - 1).choose r := by
    have h := Nat.choose_symm (show r - 1 ≤ 2 * r - 1 by omega)
    rw [show 2 * r - 1 - (r - 1) = r by omega] at h
    exact h.symm
  have hsum : ∑ j ∈ Finset.range (2 * r), (2 * r - 1).choose j = 2 ^ (2 * r - 1) := by
    have h := Nat.sum_range_choose (2 * r - 1)
    rwa [show 2 * r - 1 + 1 = 2 * r by omega] at h
  have hsub : ({r - 1, r} : Finset ℕ) ⊆ Finset.range (2 * r) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hj ⊢
    omega
  have hpair : (2 * r - 1).choose (r - 1) + (2 * r - 1).choose r ≤ 2 ^ (2 * r - 1) := by
    rw [← hsum]
    have hle := Finset.sum_le_sum_of_subset (f := fun j => (2 * r - 1).choose j) hsub
    rw [Finset.sum_pair (by omega : r - 1 ≠ r)] at hle
    exact hle
  have hpow : 2 ^ (2 * r - 1) = 2 * 4 ^ (r - 1) := by
    have heq : 2 * r - 1 = 1 + 2 * (r - 1) := by omega
    rw [heq, pow_add, pow_one, pow_mul]
    norm_num
  omega

/-- Bellman Radon lower bound on an arbitrary dyadic interval `[lo, lo + 2^d]`. -/
lemma evalBS_cDir_radon_aux {r d lo : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d)
    {p : ℕ → ℝ} (hp : ∀ i ≤ 2 ^ d, 0 ≤ p (lo + i) ∧ p (lo + i) ≤ 1)
    (ha1 : p lo < 1) (hb0 : 0 < p (lo + 2 ^ d)) :
    ((Nat.choose (2 * r - 1) r : ℝ) *
        ((1 - p lo) ^ (-(r : ℝ)) + (p (lo + 2 ^ d)) ^ (-(r : ℝ))) +
      (2 * (Nat.choose (2 * r - 1) r : ℝ) ^ 2 - (Nat.choose (2 * r - 1) r : ℝ)) *
        ((d : ℝ) - 1)) ^ (-(1 / (r : ℝ))) ≤ evalBS cDir r d lo p := by
  have hC1_raw : (1 : ℝ) ≤ (Nat.choose (2 * r - 1) r : ℝ) := by
    exact_mod_cast choose_central_odd_pos hr
  set C : ℝ := (Nat.choose (2 * r - 1) r : ℝ)
  have hC1 : (1 : ℝ) ≤ C := hC1_raw
  have hC_pos : 0 < C := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  induction d, hd using Nat.le_induction generalizing lo with
  | base =>
    simp only [evalBS, pow_one, pow_zero, Nat.cast_one, sub_self, mul_zero, add_zero] at hb0 ⊢
    set a := p lo
    set q := p (lo + 1)
    set b := p (lo + 2)
    have ha_bounds : 0 ≤ a ∧ a ≤ 1 := by simpa using hp 0 (by norm_num)
    have hq_bounds : 0 ≤ q ∧ q ≤ 1 := hp 1 (by norm_num)
    have hb_bounds : 0 ≤ b ∧ b ≤ 1 := hp 2 (by norm_num)
    have ha1' : 0 < 1 - a := by linarith
    have hb0' : 0 < b := by simpa [b] using hb0
    set M := majProb r q
    have hM0 : 0 ≤ M := majProb_nonneg hq_bounds.1 hq_bounds.2
    have hM1 : M ≤ 1 := majProb_le_one hr hq_bounds.1 hq_bounds.2
    have htail := majProb_le_choose_mul_pow hr hq_bounds.1 hq_bounds.2
    set y₁ : ℝ := C * (1 - a) ^ (-(r : ℝ))
    set y₂ : ℝ := C * b ^ (-(r : ℝ))
    have hy1 : 0 < y₁ := by positivity
    have hy2 : 0 < y₂ := by positivity
    have hradon := radon_two_term hr hM0 (by linarith : 0 ≤ 1 - M) (by ring) hy1 hy2
    have hsum_eq : y₁ + y₂ = C * ((1 - a) ^ (-(r : ℝ)) + b ^ (-(r : ℝ))) := by ring
    rw [hsum_eq] at hradon
    have hleft : (M / y₁) ^ (1 / (r : ℝ)) ≤ cDir a q := by
      unfold cDir
      have hpow : M / y₁ ≤ ((1 - a) * q) ^ r := by
        rw [div_le_iff₀ hy1]
        have heq : ((1 - a) * q) ^ r * y₁ = C * q ^ r := by
          simp only [y₁]
          rw [mul_pow, Real.rpow_neg (le_of_lt ha1'), Real.rpow_natCast]
          have hne : (1 - a) ^ r ≠ 0 := pow_ne_zero r (ne_of_gt ha1')
          field_simp
        rw [heq]
        exact htail.1
      calc (M / y₁) ^ (1 / (r : ℝ))
          ≤ (((1 - a) * q) ^ r) ^ (1 / (r : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hpow (by positivity)
        _ = (1 - a) * q := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by nlinarith)]
            have hcancel : (r : ℝ) * (1 / (r : ℝ)) = 1 := by field_simp
            rw [hcancel, Real.rpow_one]
    have hright : ((1 - M) / y₂) ^ (1 / (r : ℝ)) ≤ cDir q b := by
      unfold cDir
      have hpow : (1 - M) / y₂ ≤ ((1 - q) * b) ^ r := by
        rw [div_le_iff₀ hy2]
        have heq : ((1 - q) * b) ^ r * y₂ = C * (1 - q) ^ r := by
          simp only [y₂]
          rw [mul_pow, Real.rpow_neg (le_of_lt hb0'), Real.rpow_natCast]
          have hne : b ^ r ≠ 0 := pow_ne_zero r (ne_of_gt hb0')
          field_simp
        rw [heq]
        exact htail.2
      calc ((1 - M) / y₂) ^ (1 / (r : ℝ))
          ≤ (((1 - q) * b) ^ r) ^ (1 / (r : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hpow (by positivity)
        _ = (1 - q) * b := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by nlinarith)]
            have hcancel : (r : ℝ) * (1 / (r : ℝ)) = 1 := by field_simp
            rw [hcancel, Real.rpow_one]
    have hcomb : M * (M / y₁) ^ (1 / (r : ℝ)) + (1 - M) * ((1 - M) / y₂) ^ (1 / (r : ℝ)) ≤
        M * cDir a q + (1 - M) * cDir q b := by
      have h1 := mul_le_mul_of_nonneg_left hleft hM0
      have h2 := mul_le_mul_of_nonneg_left hright (by linarith : 0 ≤ 1 - M)
      linarith
    exact le_trans hradon hcomb
  | succ k hk ih =>
    simp only [evalBS]
    set m : ℕ := lo + 2 ^ k
    set a := p lo
    set q := p m
    set b := p (lo + 2 ^ (k + 1))
    have hhi_eq : m + 2 ^ k = lo + 2 ^ (k + 1) := by
      simp only [m]; rw [pow_succ]; omega
    have ha_bounds : 0 ≤ a ∧ a ≤ 1 := by simpa [a] using hp 0 (by positivity)
    have hq_bounds : 0 ≤ q ∧ q ≤ 1 := hp (2 ^ k) (by rw [pow_succ]; omega)
    have hb_bounds : 0 ≤ b ∧ b ≤ 1 := hp (2 ^ (k + 1)) le_rfl
    have ha1' : 0 < 1 - a := by linarith
    have hb0' : 0 < b := hb0
    set A : ℝ := (1 - a) ^ (-(r : ℝ))
    set B : ℝ := b ^ (-(r : ℝ))
    set Dk : ℝ := (2 * C ^ 2 - C) * ((k : ℝ) - 1)
    set Dk1 : ℝ := (2 * C ^ 2 - C) * (((k + 1 : ℕ) : ℝ) - 1)
    have hA1 : 1 ≤ A := by
      simp only [A]
      rw [Real.rpow_neg (le_of_lt ha1'), Real.rpow_natCast]
      rw [one_le_inv₀ (pow_pos ha1' r)]
      exact pow_le_one₀ (le_of_lt ha1') (by linarith)
    have hB1 : 1 ≤ B := by
      simp only [B]
      rw [Real.rpow_neg (le_of_lt hb0'), Real.rpow_natCast]
      rw [one_le_inv₀ (pow_pos hb0' r)]
      exact pow_le_one₀ (le_of_lt hb0') hb_bounds.2
    have h2C : 0 ≤ 2 * C ^ 2 - C := by nlinarith
    have hDk_nn : 0 ≤ Dk := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact mul_nonneg h2C (by linarith)
    have hDk1_eq : Dk1 = Dk + (2 * C ^ 2 - C) := by
      simp only [Dk1, Dk]; push_cast; ring
    have hL_dom : ∀ i ≤ 2 ^ k, 0 ≤ p (lo + i) ∧ p (lo + i) ≤ 1 :=
      fun i hi => hp i (by rw [pow_succ]; omega)
    have hR_dom : ∀ i ≤ 2 ^ k, 0 ≤ p (m + i) ∧ p (m + i) ≤ 1 :=
      fun i hi => by
        have hidx : m + i = lo + (2 ^ k + i) := by simp only [m]; omega
        rw [hidx]
        exact hp (2 ^ k + i) (by rw [pow_succ]; omega)
    by_cases hq0 : q = 0
    · -- `q = 0`: goes deterministically right to `[m, lo + 2^(k+1)]`
      have hM : majProb r q = 0 := by rw [hq0, majProb_zero hr]
      rw [hM, zero_mul, zero_add, sub_zero, one_mul]
      have hR := ih (lo := m) hR_dom (by change q < 1; linarith) (by rwa [hhi_eq])
      rw [hhi_eq] at hR
      have hq_pow : (1 - p m) ^ (-(r : ℝ)) = 1 := by
        change (1 - q) ^ (-(r : ℝ)) = 1
        rw [hq0, sub_zero, Real.one_rpow]
      rw [hq_pow] at hR
      have hden_pos : 0 < C * (1 + B) + Dk := by nlinarith
      have hden_le : C * (1 + B) + Dk ≤ C * (A + B) + Dk1 := by nlinarith
      have hneg : (C * (A + B) + Dk1) ^ (-(1 / (r : ℝ))) ≤
          (C * (1 + B) + Dk) ^ (-(1 / (r : ℝ))) :=
        Real.rpow_le_rpow_of_nonpos hden_pos hden_le (neg_nonpos.mpr (by positivity))
      exact le_trans hneg hR
    · by_cases hq1 : q = 1
      · -- `q = 1`: goes deterministically left to `[lo, m]`
        have hM : majProb r q = 1 := by rw [hq1, majProb_one_arg hr]
        rw [hM, one_mul, sub_self, zero_mul, add_zero]
        have hL := ih (lo := lo) hL_dom ha1 (by change 0 < q; linarith)
        have hq_pow : (p m) ^ (-(r : ℝ)) = 1 := by
          change q ^ (-(r : ℝ)) = 1
          rw [hq1, Real.one_rpow]
        rw [hq_pow] at hL
        have hden_pos : 0 < C * (A + 1) + Dk := by nlinarith
        have hden_le : C * (A + 1) + Dk ≤ C * (A + B) + Dk1 := by nlinarith
        have hneg : (C * (A + B) + Dk1) ^ (-(1 / (r : ℝ))) ≤
            (C * (A + 1) + Dk) ^ (-(1 / (r : ℝ))) :=
          Real.rpow_le_rpow_of_nonpos hden_pos hden_le (neg_nonpos.mpr (by positivity))
        exact le_trans hneg hL
      · -- `0 < q < 1`: both branches active; apply Radon's inequality
        have hq_pos : 0 < q := lt_of_le_of_ne hq_bounds.1 (Ne.symm hq0)
        have hq_lt1 : q < 1 := lt_of_le_of_ne hq_bounds.2 hq1
        have h1q_pos : 0 < 1 - q := by linarith
        set M := majProb r q
        have hM_pos : 0 < M := lt_of_lt_of_le (pow_pos hq_pos _) (majProb_ge_pow hr hq_bounds.1 hq_bounds.2)
        have h1M_pos : 0 < 1 - M := by
          rw [← majProb_one_sub hr q]
          exact lt_of_lt_of_le (pow_pos h1q_pos _)
            (majProb_ge_pow hr (le_of_lt h1q_pos) (by linarith))
        have hL := ih (lo := lo) hL_dom ha1 hq_pos
        have hR := ih (lo := m) hR_dom hq_lt1 (by rwa [hhi_eq])
        rw [hhi_eq] at hR
        set X₁ : ℝ := C * (A + q ^ (-(r : ℝ))) + Dk
        set X₂ : ℝ := C * ((1 - q) ^ (-(r : ℝ)) + B) + Dk
        have hX1_pos : 0 < X₁ := by
          have : 0 < q ^ (-(r : ℝ)) := Real.rpow_pos_of_pos hq_pos _
          nlinarith
        have hX2_pos : 0 < X₂ := by
          have : 0 < (1 - q) ^ (-(r : ℝ)) := Real.rpow_pos_of_pos h1q_pos _
          nlinarith
        set y₁ : ℝ := M * X₁
        set y₂ : ℝ := (1 - M) * X₂
        have hy1 : 0 < y₁ := mul_pos hM_pos hX1_pos
        have hy2 : 0 < y₂ := mul_pos h1M_pos hX2_pos
        have hradon := radon_two_term hr (le_of_lt hM_pos) (le_of_lt h1M_pos) (by ring) hy1 hy2
        have hinv1 : (M / y₁) ^ (1 / (r : ℝ)) = X₁ ^ (-(1 / (r : ℝ))) := by
          have hdiv : M / y₁ = X₁⁻¹ := by
            simp only [y₁]; field_simp
          rw [hdiv, Real.inv_rpow (le_of_lt hX1_pos), ← Real.rpow_neg (le_of_lt hX1_pos)]
        have hinv2 : ((1 - M) / y₂) ^ (1 / (r : ℝ)) = X₂ ^ (-(1 / (r : ℝ))) := by
          have hdiv : (1 - M) / y₂ = X₂⁻¹ := by
            simp only [y₂]; field_simp
          rw [hdiv, Real.inv_rpow (le_of_lt hX2_pos), ← Real.rpow_neg (le_of_lt hX2_pos)]
        rw [hinv1, hinv2] at hradon
        have htail := majProb_le_choose_mul_pow hr hq_bounds.1 hq_bounds.2
        have hMq : M * q ^ (-(r : ℝ)) ≤ C := by
          rw [Real.rpow_neg (le_of_lt hq_pos), Real.rpow_natCast,
            ← div_eq_mul_inv, div_le_iff₀ (pow_pos hq_pos r)]
          exact htail.1
        have h1Mq : (1 - M) * (1 - q) ^ (-(r : ℝ)) ≤ C := by
          rw [Real.rpow_neg (le_of_lt h1q_pos), Real.rpow_natCast,
            ← div_eq_mul_inv, div_le_iff₀ (pow_pos h1q_pos r)]
          exact htail.2
        have hAB : (1 - M) * A + M * B ≥ 1 := by
          have h1' : 1 - M ≤ (1 - M) * A := by
            simpa using mul_le_mul_of_nonneg_left hA1 (le_of_lt h1M_pos)
          have h2' : M ≤ M * B := by
            simpa using mul_le_mul_of_nonneg_left hB1 (le_of_lt hM_pos)
          linarith only [h1', h2']
        have hY_le : y₁ + y₂ ≤ C * (A + B) + Dk1 := by
          have hY_exp : y₁ + y₂ =
              C * (A + B - ((1 - M) * A + M * B)) +
              C * (M * q ^ (-(r : ℝ)) + (1 - M) * (1 - q) ^ (-(r : ℝ))) + Dk := by
            simp only [y₁, y₂, X₁, X₂]; ring
          have h1' : C * (A + B - ((1 - M) * A + M * B)) ≤ C * (A + B - 1) :=
            mul_le_mul_of_nonneg_left (by linarith only [hAB]) (le_of_lt hC_pos)
          have h2' : C * (M * q ^ (-(r : ℝ)) + (1 - M) * (1 - q) ^ (-(r : ℝ))) ≤ C * (2 * C) :=
            mul_le_mul_of_nonneg_left (by linarith only [hMq, h1Mq]) (le_of_lt hC_pos)
          have h3' : C * (A + B - 1) + C * (2 * C) + Dk = C * (A + B) + Dk1 := by
            rw [hDk1_eq]; ring
          linarith only [hY_exp, h1', h2', h3']
        have hY_pos : 0 < y₁ + y₂ := add_pos hy1 hy2
        have hneg : (C * (A + B) + Dk1) ^ (-(1 / (r : ℝ))) ≤ (y₁ + y₂) ^ (-(1 / (r : ℝ))) :=
          Real.rpow_le_rpow_of_nonpos hY_pos hY_le (neg_nonpos.mpr (by positivity))
        have hcomb : M * X₁ ^ (-(1 / (r : ℝ))) + (1 - M) * X₂ ^ (-(1 / (r : ℝ))) ≤
            M * evalBS cDir r k lo p + (1 - M) * evalBS cDir r k m p :=
          add_le_add (mul_le_mul_of_nonneg_left hL (le_of_lt hM_pos))
            (mul_le_mul_of_nonneg_left hR (le_of_lt h1M_pos))
        exact le_trans hneg (le_trans hradon hcomb)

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
  have _ := ha0
  have _ := hb1
  have h1 := evalBS_cDir_radon_aux hr hd (lo := 0) (p := p)
    (fun i hi => by simpa using hp.1 i hi)
    (by simpa [hp.2.1] using ha1)
    (by simpa [hp.2.2] using hb0)
  simp only [zero_add, hp.2.1, hp.2.2] at h1
  have h2 := evalBS_cDir_le_cNeq hr (d := d) (lo := 0) (p := p)
    (fun i hi => by simpa using hp.1 i hi)
  have hC1_raw : (1 : ℝ) ≤ (Nat.choose (2 * r - 1) r : ℝ) := by
    exact_mod_cast choose_central_odd_pos hr
  have hC4_raw : (Nat.choose (2 * r - 1) r : ℝ) ≤ (4 : ℝ) ^ (r - 1) := by
    have h := choose_central_odd_le_four_pow hr
    exact_mod_cast h
  set C : ℝ := (Nat.choose (2 * r - 1) r : ℝ)
  have hC1 : (1 : ℝ) ≤ C := hC1_raw
  have hC4 : C ≤ (4 : ℝ) ^ (r - 1) := hC4_raw
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2C_nn : 0 ≤ 2 * C ^ 2 - C := by nlinarith
  have hden_pos : 0 < 2 * C + (2 * C ^ 2 - C) * ((d : ℝ) - 1) := by
    have : 0 ≤ (2 * C ^ 2 - C) * ((d : ℝ) - 1) := mul_nonneg h2C_nn (by linarith)
    linarith
  have hden_le : 2 * C + (2 * C ^ 2 - C) * ((d : ℝ) - 1) ≤ (16 : ℝ) ^ r * (d : ℝ) := by
    have hstep1 : 2 * C + (2 * C ^ 2 - C) * ((d : ℝ) - 1) ≤ 2 * C ^ 2 * (d : ℝ) := by
      nlinarith
    have hCsq : C ^ 2 ≤ (16 : ℝ) ^ (r - 1) := by
      calc C ^ 2 ≤ ((4 : ℝ) ^ (r - 1)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hC4 2
        _ = (16 : ℝ) ^ (r - 1) := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h2_16 : 2 * (16 : ℝ) ^ (r - 1) ≤ (16 : ℝ) ^ r := by
      conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      have : (0 : ℝ) ≤ (16 : ℝ) ^ (r - 1) := by positivity
      linarith
    calc 2 * C + (2 * C ^ 2 - C) * ((d : ℝ) - 1)
        ≤ 2 * C ^ 2 * (d : ℝ) := hstep1
      _ ≤ 2 * (16 : ℝ) ^ (r - 1) * (d : ℝ) := by nlinarith
      _ ≤ (16 : ℝ) ^ r * (d : ℝ) := by nlinarith
  have h16_eq : ((16 : ℝ) ^ r * (d : ℝ)) ^ (-(1 / (r : ℝ))) =
      (1 / 16 : ℝ) * (d : ℝ) ^ (-(1 / (r : ℝ))) := by
    rw [Real.mul_rpow (by positivity) (le_of_lt hd_pos)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hcancel : (r : ℝ) * -(1 / (r : ℝ)) = -1 := by field_simp
    rw [hcancel, Real.rpow_neg_one]
    norm_num
  have h3a : (1 / 16 : ℝ) * (d : ℝ) ^ (-(1 / (r : ℝ))) ≤
      (2 * C + (2 * C ^ 2 - C) * ((d : ℝ) - 1)) ^ (-(1 / (r : ℝ))) := by
    rw [← h16_eq]
    exact Real.rpow_le_rpow_of_nonpos hden_pos hden_le (neg_nonpos.mpr (by positivity))
  have h3b : (2 * C + (2 * C ^ 2 - C) * ((d : ℝ) - 1)) ^ (-(1 / (r : ℝ))) ≤
      minimaxBS cDir r d 0 1 := by
    apply le_minimaxBS (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    intro q hq
    have hq_lb := evalBS_cDir_radon_aux hr hd (lo := 0) (p := q)
      (fun i hi => by simpa using hq.1 i hi)
      (by simp [hq.2.1]) (by simp [hq.2.2])
    simp only [zero_add, hq.2.1, hq.2.2, sub_zero, Real.one_rpow] at hq_lb
    have heq : C * (1 + 1) + (2 * C ^ 2 - C) * ((d : ℝ) - 1) =
        2 * C + (2 * C ^ 2 - C) * ((d : ℝ) - 1) := by ring
    rwa [heq] at hq_lb
  have h3c := minimaxBS_cDir_le_cNeq hr (d := d) (a := 0) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h1, h2, h3a, h3b, h3c⟩

/-- Exact formula for `evalBS cNeq 1 2 0 p` in terms of `x = p 1, q = p 2, y = p 3`. -/
lemma evalBS_cNeq_one_two (p : ℕ → ℝ) (hp0 : p 0 = 0) (hp4 : p 4 = 1) :
    evalBS cNeq 1 2 0 p =
      p 2 * (p 2 + (1 - 3 * p 2) * p 1 + 2 * p 2 * (p 1) ^ 2) +
      (1 - p 2) * ((1 - p 2) + (1 - 3 * (1 - p 2)) * (1 - p 3) +
        2 * (1 - p 2) * (1 - p 3) ^ 2) := by
  simp only [evalBS, majProb_one, cNeq, zero_add, pow_one, pow_zero]
  norm_num [hp0, hp4]
  ring

/-- Global algebraic lower bound `3 / 7 ≤ evalBS cNeq 1 2 0 p` over all unrestricted
`(p 1, p 2, p 3) ∈ [0, 1]^3`, plus exact characterization of equality. -/
lemma evalBS_cNeq_one_two_ge_three_sevenths {p : ℕ → ℝ} (hp : IsProverVec 4 0 1 p) :
    3 / 7 ≤ evalBS cNeq 1 2 0 p ∧
      (evalBS cNeq 1 2 0 p = 3 / 7 ↔
        (p 1 = 0 ∧ p 2 = 2 / 7 ∧ p 3 = 3 / 5) ∨
        (p 1 = 2 / 5 ∧ p 2 = 5 / 7 ∧ p 3 = 1)) := by
  have h0 : p 0 = 0 := hp.2.1
  have h4 : p 4 = 1 := hp.2.2
  have hx := hp.1 1 (by norm_num)
  have hq := hp.1 2 (by norm_num)
  have hy := hp.1 3 (by norm_num)
  set x := p 1
  set q := p 2
  set y := p 3
  have hexpr : evalBS cNeq 1 2 0 p =
      q * (q + (1 - 3 * q) * x + 2 * q * x ^ 2) +
      (1 - q) * ((1 - q) + (1 - 3 * (1 - q)) * (1 - y) + 2 * (1 - q) * (1 - y) ^ 2) :=
    evalBS_cNeq_one_two p h0 h4
  set L := q + (1 - 3 * q) * x + 2 * q * x ^ 2
  set R := (1 - q) + (1 - 3 * (1 - q)) * (1 - y) + 2 * (1 - q) * (1 - y) ^ 2
  have hR_id : 8 * (1 - q) * R =
      (6 * (1 - q) - (1 - q) ^ 2 - 1) + (4 * (1 - q) * (1 - y) - (3 * (1 - q) - 1)) ^ 2 := by
    simp only [R]; ring
  have hL_id : 8 * q * L =
      (6 * q - q ^ 2 - 1) + (4 * q * x - (3 * q - 1)) ^ 2 := by
    simp only [L]; ring
  have h8R_le : 6 * (1 - q) - (1 - q) ^ 2 - 1 ≤ 8 * (1 - q) * R := by
    have hsq := sq_nonneg (4 * (1 - q) * (1 - y) - (3 * (1 - q) - 1))
    linarith only [hR_id, hsq]
  have h8L_le : 6 * q - q ^ 2 - 1 ≤ 8 * q * L := by
    have hsq := sq_nonneg (4 * q * x - (3 * q - 1))
    linarith only [hL_id, hsq]
  have hL_ge_of : q ≤ 1 / 3 → q ≤ L := fun hq1 => by
    have t1 : 0 ≤ (1 - 3 * q) * x := mul_nonneg (by linarith only [hq1]) hx.1
    have t2 : 0 ≤ 2 * q * x ^ 2 := mul_nonneg (by linarith only [hq.1]) (sq_nonneg x)
    have hdef : L = q + (1 - 3 * q) * x + 2 * q * x ^ 2 := rfl
    linarith only [hdef, t1, t2]
  have hR_ge_of : 2 / 3 ≤ q → 1 - q ≤ R := fun hq2 => by
    have t1 : 0 ≤ (1 - 3 * (1 - q)) * (1 - y) :=
      mul_nonneg (by linarith only [hq2]) (by linarith only [hy.2])
    have t2 : 0 ≤ 2 * (1 - q) * (1 - y) ^ 2 :=
      mul_nonneg (by linarith only [hq.2]) (sq_nonneg (1 - y))
    have hdef : R = (1 - q) + (1 - 3 * (1 - q)) * (1 - y) + 2 * (1 - q) * (1 - y) ^ 2 := rfl
    linarith only [hdef, t1, t2]
  have hquad1 : 8 * (q * q) + (6 * (1 - q) - (1 - q) ^ 2 - 1) =
      24 / 7 + 7 * (q - 2 / 7) ^ 2 := by ring
  have hquad3 : 8 * ((1 - q) * (1 - q)) + (6 * q - q ^ 2 - 1) =
      24 / 7 + 7 * (q - 5 / 7) ^ 2 := by ring
  have hquad2 : (6 * q - q ^ 2 - 1) + (6 * (1 - q) - (1 - q) ^ 2 - 1) =
      31 / 9 + 2 * ((q - 1 / 3) * (2 / 3 - q)) := by ring
  have hge : 3 / 7 ≤ q * L + (1 - q) * R := by
    by_cases hq1 : q ≤ 1 / 3
    · have hqL : q * q ≤ q * L := mul_le_mul_of_nonneg_left (hL_ge_of hq1) hq.1
      have hsq := sq_nonneg (q - 2 / 7)
      linarith only [hqL, h8R_le, hquad1, hsq]
    · by_cases hq2 : q ≤ 2 / 3
      · have hmid : 0 ≤ (q - 1 / 3) * (2 / 3 - q) :=
          mul_nonneg (by linarith only [hq1]) (by linarith only [hq2])
        linarith only [h8L_le, h8R_le, hquad2, hmid]
      · have h1qR : (1 - q) * (1 - q) ≤ (1 - q) * R :=
          mul_le_mul_of_nonneg_left (hR_ge_of (by linarith only [hq2])) (by linarith only [hq.2])
        have hsq := sq_nonneg (q - 5 / 7)
        linarith only [h1qR, h8L_le, hquad3, hsq]
  refine ⟨by rw [hexpr]; exact hge, ?_⟩
  rw [hexpr]
  constructor
  · intro heq
    by_cases hq1 : q ≤ 1 / 3
    · left
      have hL_ge := hL_ge_of hq1
      have hqL : q * q ≤ q * L := mul_le_mul_of_nonneg_left hL_ge hq.1
      have hsq := sq_nonneg (q - 2 / 7)
      have hq_sq0 : (q - 2 / 7) ^ 2 = 0 := by linarith only [hqL, h8R_le, hquad1, heq, hsq]
      have hq_eq : q = 2 / 7 := by linarith only [eq_zero_of_pow_eq_zero hq_sq0]
      have hR_eq_val : 8 * (1 - q) * R = 6 * (1 - q) - (1 - q) ^ 2 - 1 := by
        linarith only [hqL, h8R_le, hquad1, heq, hq_sq0]
      have hsq_R : (4 * (1 - q) * (1 - y) - (3 * (1 - q) - 1)) ^ 2 = 0 := by
        linarith only [hR_id, hR_eq_val]
      have hy_eq : y = 3 / 5 := by
        have h0' := eq_zero_of_pow_eq_zero hsq_R
        rw [hq_eq] at h0'
        linarith only [h0']
      have hqL_eq : q * L = q * q := by linarith only [hqL, hR_eq_val, hquad1, heq, hq_sq0]
      have hL_eq : L = q := by rw [hq_eq] at hqL_eq ⊢; linarith only [hqL_eq]
      have hx_eq : x = 0 := by
        have hdef : L = q + (1 - 3 * q) * x + 2 * q * x ^ 2 := rfl
        rw [hq_eq] at hdef hL_eq
        have hsqx : 0 ≤ x ^ 2 := sq_nonneg x
        linarith only [hdef, hL_eq, hx.1, hsqx]
      exact ⟨hx_eq, hq_eq, hy_eq⟩
    · by_cases hq2 : q ≤ 2 / 3
      · exfalso
        have hmid : 0 ≤ (q - 1 / 3) * (2 / 3 - q) :=
          mul_nonneg (by linarith only [hq1]) (by linarith only [hq2])
        linarith only [h8L_le, h8R_le, hquad2, hmid, heq]
      · right
        have hR_ge := hR_ge_of (by linarith only [hq2])
        have h1qR : (1 - q) * (1 - q) ≤ (1 - q) * R :=
          mul_le_mul_of_nonneg_left hR_ge (by linarith only [hq.2])
        have hsq := sq_nonneg (q - 5 / 7)
        have hq_sq0 : (q - 5 / 7) ^ 2 = 0 := by linarith only [h1qR, h8L_le, hquad3, heq, hsq]
        have hq_eq : q = 5 / 7 := by linarith only [eq_zero_of_pow_eq_zero hq_sq0]
        have hL_eq_val : 8 * q * L = 6 * q - q ^ 2 - 1 := by
          linarith only [h1qR, h8L_le, hquad3, heq, hq_sq0]
        have hsq_L : (4 * q * x - (3 * q - 1)) ^ 2 = 0 := by
          linarith only [hL_id, hL_eq_val]
        have hx_eq : x = 2 / 5 := by
          have h0' := eq_zero_of_pow_eq_zero hsq_L
          rw [hq_eq] at h0'
          linarith only [h0']
        have h1qR_eq : (1 - q) * R = (1 - q) * (1 - q) := by
          linarith only [h1qR, hL_eq_val, hquad3, heq, hq_sq0]
        have hR_eq : R = 1 - q := by rw [hq_eq] at h1qR_eq ⊢; linarith only [h1qR_eq]
        have hy_eq : y = 1 := by
          have hdef : R = (1 - q) + (1 - 3 * (1 - q)) * (1 - y) + 2 * (1 - q) * (1 - y) ^ 2 := rfl
          rw [hq_eq] at hdef hR_eq
          have hsqy : 0 ≤ (1 - y) ^ 2 := sq_nonneg (1 - y)
          linarith only [hdef, hR_eq, hy.2, hsqy]
        exact ⟨hx_eq, hq_eq, hy_eq⟩
  · rintro (⟨hx_eq, hq_eq, hy_eq⟩ | ⟨hx_eq, hq_eq, hy_eq⟩)
    · simp only [L, R, hx_eq, hq_eq, hy_eq]; norm_num
    · simp only [L, R, hx_eq, hq_eq, hy_eq]; norm_num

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
  -- Depth 1: witness `(0, 1/2, 1)`
  let w1 : ℕ → ℝ := fun i => if i = 0 then 0 else if i = 1 then 1 / 2 else 1
  have hw1 : IsProverVec 2 0 1 w1 := by
    refine ⟨fun i _ => ?_, by simp [w1], by simp [w1]⟩
    by_cases h0 : i = 0
    · simp [w1, h0]
    · by_cases h1 : i = 1
      · simp [w1, h1]; norm_num
      · simp [w1, h0, h1]
  have hw1_eval_dir : evalBS cDir 1 1 0 w1 = 1 / 2 := by
    simp [evalBS, majProb_one, cDir, w1]; norm_num
  have hw1_eval_neq : evalBS cNeq 1 1 0 w1 = 1 / 2 := by
    simp [evalBS, majProb_one, cNeq, w1]; norm_num
  have hd1_dir_lb : 1 / 2 ≤ minimaxBS cDir 1 1 0 1 := by
    apply le_minimaxBS (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    intro p hp
    simp only [evalBS, majProb_one, cDir, zero_add, pow_zero]
    have hp2 : p 2 = 1 := by simpa using hp.2.2
    rw [hp.2.1, show (1 + 1 : ℕ) = 2 by rfl, hp2]
    nlinarith [sq_nonneg (p 1 - 1 / 2)]
  have hd1_dir : minimaxBS cDir 1 1 0 1 = 1 / 2 := by
    apply le_antisymm _ hd1_dir_lb
    calc minimaxBS cDir 1 1 0 1 ≤ evalBS cDir 1 1 0 w1 := minimaxBS_le_cDir le_rfl hw1
      _ = 1 / 2 := hw1_eval_dir
  have hd1_neq : minimaxBS cNeq 1 1 0 1 = 1 / 2 := by
    apply le_antisymm
    · calc minimaxBS cNeq 1 1 0 1 ≤ evalBS cNeq 1 1 0 w1 := minimaxBS_le_cNeq le_rfl hw1
        _ = 1 / 2 := hw1_eval_neq
    · calc (1 / 2 : ℝ) = minimaxBS cDir 1 1 0 1 := hd1_dir.symm
        _ ≤ minimaxBS cNeq 1 1 0 1 :=
          minimaxBS_cDir_le_cNeq le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- Depth 2 directed: witness `(0, 1/3, 1/2, 2/3, 1)`
  let w2dir : ℕ → ℝ := fun i => match i with
    | 0 => 0
    | 1 => 1 / 3
    | 2 => 1 / 2
    | 3 => 2 / 3
    | _ => 1
  have hw2dir : IsProverVec 4 0 1 w2dir := by
    refine ⟨fun i hi => ?_, rfl, rfl⟩
    interval_cases i <;> simp [w2dir] <;> norm_num
  have hw2dir_eval : evalBS cDir 1 2 0 w2dir = 1 / 3 := by
    simp [evalBS, majProb_one, cDir, w2dir]; norm_num
  have hd2_dir : minimaxBS cDir 1 2 0 1 = 1 / 3 := by
    apply le_antisymm
    · calc minimaxBS cDir 1 2 0 1 ≤ evalBS cDir 1 2 0 w2dir := minimaxBS_le_cDir le_rfl hw2dir
        _ = 1 / 3 := hw2dir_eval
    · have hrad := (evalBS_radon_lower_bound (r := 1) (d := 2) le_rfl (by omega)
        (a := 0) (b := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw2dir).2.2.2.1
      norm_num at hrad
      exact hrad
  -- Depth 2 disagreement: witnesses `(0, 0, 2/7, 3/5, 1)` and `(0, 2/5, 5/7, 1, 1)`
  let w2a : ℕ → ℝ := fun i => match i with
    | 0 => 0
    | 1 => 0
    | 2 => 2 / 7
    | 3 => 3 / 5
    | _ => 1
  let w2b : ℕ → ℝ := fun i => match i with
    | 0 => 0
    | 1 => 2 / 5
    | 2 => 5 / 7
    | 3 => 1
    | _ => 1
  have hw2a : IsProverVec 4 0 1 w2a := by
    refine ⟨fun i hi => ?_, rfl, rfl⟩
    interval_cases i <;> simp [w2a] <;> norm_num
  have hw2b : IsProverVec 4 0 1 w2b := by
    refine ⟨fun i hi => ?_, rfl, rfl⟩
    interval_cases i <;> simp [w2b] <;> norm_num
  have hw2a_eval : evalBS cNeq 1 2 0 w2a = 3 / 7 := by
    simp [evalBS, majProb_one, cNeq, w2a]; norm_num
  have hw2b_eval : evalBS cNeq 1 2 0 w2b = 3 / 7 := by
    simp [evalBS, majProb_one, cNeq, w2b]; norm_num
  have hd2_neq : minimaxBS cNeq 1 2 0 1 = 3 / 7 := by
    apply le_antisymm
    · calc minimaxBS cNeq 1 2 0 1 ≤ evalBS cNeq 1 2 0 w2a := minimaxBS_le_cNeq le_rfl hw2a
        _ = 3 / 7 := hw2a_eval
    · apply le_minimaxBS (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      intro p hp
      exact (evalBS_cNeq_one_two_ge_three_sevenths hp).1
  refine ⟨hd1_dir, hd1_neq, hd2_dir, hd2_neq,
    ⟨w2dir, hw2dir, hw2dir_eval, rfl, rfl, rfl⟩,
    ⟨w2a, w2b, hw2a, hw2b, hw2a_eval, hw2b_eval, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun p hp => (evalBS_cNeq_one_two_ge_three_sevenths hp).2⟩

end CrossExamDebateCollapse
