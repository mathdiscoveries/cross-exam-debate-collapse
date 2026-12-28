/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CrossExamDebateCollapse.BellmanCollapse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Right-Spine Upper Bound and Arbitrary-Schedule Threshold (`CrossExamDebateCollapse.RightSpine`)

Proves:
- Theorem 2.1(4) (`rightSpine_upper_bound`): explicit right-spine prover vector achieving
  `evalBS cDir ≤ evalBS cNeq ≤ (2^r + (d - 1) * r * α_r)^(-1/r) ≤ (1 / 2) * (1 + (d - 1) / (8r))^(-1/r)`;
- Theorem 2.1(5a) (`arbitrary_schedule_query_lower_bound`): for `d ≥ 2`, `c ∈ (0, 1/2]` and
  `Q > 0`, every finite randomized mixture of depth-indexed odd sample schedules
  (`rSched i j ≥ 1` for all `j < d`), each of total budget at most `Q`, that guarantees expected
  disagreement catch at least `c` against every valid prover vector with endpoints `(0, 1)`
  satisfies `Q ≥ (d / (2 * log (2 / c))) * (log ⌊d / 2⌋ - log (log (1 / c)))`. The proof uses one
  constant-spine prover vector that does not depend on the schedule;
- Theorem 2.1(5b) (`loglog_schedule_achieves_const`): constant `r = max 1 (Nat.clog 2 d)`
  achieves worst-case directed and disagreement catch probability at least `1 / 32`.
-/

@[expose] public section

namespace CrossExamDebateCollapse

/-- Scalar right-spine recurrence `u_d` for uniform odd majority `k = 2r - 1`. -/
noncomputable def spineU (r : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | j + 2 =>
    let u := spineU r (j + 1)
    let q := (r : ℝ) / ((r : ℝ) + 1) * u
    majProb r q * q + (1 - majProb r q) * u

/-- Explicit right-spine prover vector on `{0, ..., 2^d}` realizing `evalBS cNeq = spineU r d`. -/
noncomputable def spineVec (r : ℕ) : ℕ → ℕ → ℝ
  | 0, i => if i = 0 then 0 else 1
  | 1, i => if i = 0 then 0 else if i = 1 then 1 / 2 else 1
  | d + 2, i =>
    let m := 2 ^ (d + 1)
    if i < m then 0
    else if i = m then (r : ℝ) / ((r : ℝ) + 1) * spineU r (d + 1)
    else spineVec r (d + 1) (i - m)

/-- Schedule-independent constant-spine prover vector on `{0, ..., 2^d}` with value `x` at all
preterminal right-spine midpoints and `1 / 2` at the final spine midpoint `2^d - 1`. -/
noncomputable def constSpineVec (x : ℝ) : ℕ → ℕ → ℝ
  | 0, i => if i = 0 then 0 else 1
  | 1, i => if i = 0 then 0 else if i = 1 then 1 / 2 else 1
  | d + 2, i =>
    let m := 2 ^ (d + 1)
    if i < m then 0
    else if i = m then x
    else constSpineVec x (d + 1) (i - m)

lemma spineU_bounds {r : ℕ} (hr : 1 ≤ r) {d : ℕ} (hd : 1 ≤ d) :
    0 < spineU r d ∧ spineU r d ≤ 1 / 2 := by
  induction d, hd using Nat.le_induction with
  | base => simp only [spineU]; constructor <;> norm_num
  | succ k hk ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [spineU]
    set u := spineU r (k' + 1)
    have hu_pos : 0 < u := ih.1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    set q := (r : ℝ) / ((r : ℝ) + 1) * u
    have hq_pos : 0 < q := by positivity
    have hq_le_u : q ≤ u := by
      have hfrac : (r : ℝ) / ((r : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith
    have hq1 : q ≤ 1 := by linarith [ih.2]
    have hM0 : 0 ≤ majProb r q := majProb_nonneg (le_of_lt hq_pos) hq1
    have hM1 : majProb r q ≤ 1 := majProb_le_one hr (le_of_lt hq_pos) hq1
    constructor
    · nlinarith
    · nlinarith [ih.2]

lemma isProverVec_spineVec {r d : ℕ} (hr : 1 ≤ r) :
    IsProverVec (2 ^ d) 0 1 (spineVec r d) := by
  induction d with
  | zero =>
    refine ⟨fun i _ => ?_, by simp [spineVec], by simp [spineVec]⟩
    by_cases h0 : i = 0 <;> simp [spineVec, h0]
  | succ d ih =>
    cases d with
    | zero =>
      refine ⟨fun i _ => ?_, by simp [spineVec], by simp [spineVec]⟩
      by_cases h0 : i = 0
      · simp [spineVec, h0]
      · by_cases h1 : i = 1
        · simp [spineVec, h1]; norm_num
        · simp [spineVec, h0, h1]
    | succ d' =>
      set m := 2 ^ (d' + 1)
      have hm_pos : 0 < m := by positivity
      have h2m : 2 ^ (d' + 2) = m + m := by simp only [m, pow_succ]; omega
      have hu := spineU_bounds hr (show 1 ≤ d' + 1 by omega)
      have hu_pos : 0 < spineU r (d' + 1) := hu.1
      have hq_nn : 0 ≤ (r : ℝ) / ((r : ℝ) + 1) * spineU r (d' + 1) := by positivity
      have hq_le1 : (r : ℝ) / ((r : ℝ) + 1) * spineU r (d' + 1) ≤ 1 := by
        have hfrac : (r : ℝ) / ((r : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        nlinarith [hu.2]
      refine ⟨fun i hi => ?_, ?_, ?_⟩
      · simp only [spineVec]
        split_ifs with hlt heq
        · norm_num
        · exact ⟨hq_nn, hq_le1⟩
        · exact ih.1 (i - m) (by omega)
      · change (if 0 < m then 0 else _) = 0
        simp [hm_pos]
      · change (if 2 ^ (d' + 2) < m then 0 else if 2 ^ (d' + 2) = m then _ else
          spineVec r (d' + 1) (2 ^ (d' + 2) - m)) = 1
        have hnotlt : ¬ 2 ^ (d' + 2) < m := by omega
        have hnoteq : ¬ 2 ^ (d' + 2) = m := by omega
        simp only [hnotlt, hnoteq, ↓reduceIte]
        have hsub : 2 ^ (d' + 2) - m = 2 ^ (d' + 1) := by omega
        rw [hsub]
        exact ih.2.2

lemma evalBSSched_cNeq_all_zero_interior {rSched : ℕ → ℕ} {d lvl lo : ℕ}
    (hd : 1 ≤ d) (hr : ∀ j < d, 1 ≤ rSched (lvl + j))
    {p : ℕ → ℝ} (hp : ∀ i, 0 < i → i < 2 ^ d → p (lo + i) = 0) :
    evalBSSched cNeq rSched d lvl lo p = p (lo + 2 ^ d) := by
  induction d, hd using Nat.le_induction generalizing lvl lo with
  | base =>
    simp only [evalBSSched, pow_zero]
    have hm : p (lo + 1) = 0 := hp 1 (by omega) (by norm_num)
    have hr0 : 1 ≤ rSched lvl := by simpa using hr 0 (by omega)
    rw [hm, majProb_zero hr0]
    simp only [zero_mul, zero_add, sub_zero, one_mul, cNeq]
    rw [show lo + 1 + 1 = lo + 2 ^ 1 by norm_num]
  | succ k hk ih =>
    simp only [evalBSSched]
    have h2k_pos : 0 < 2 ^ k := by positivity
    have h2k_lt : 2 ^ k < 2 ^ (k + 1) := by rw [pow_succ]; omega
    have hm : p (lo + 2 ^ k) = 0 := hp (2 ^ k) h2k_pos h2k_lt
    have hr0 : 1 ≤ rSched lvl := by simpa using hr 0 (by omega)
    rw [hm, majProb_zero hr0]
    simp only [zero_mul, zero_add, sub_zero, one_mul]
    have hR := ih (lvl := lvl + 1) (lo := lo + 2 ^ k)
      (fun j hj => by rw [show lvl + 1 + j = lvl + (j + 1) by omega]; exact hr (j + 1) (by omega))
      (fun i hi0 hi => by
        rw [add_assoc]
        exact hp (2 ^ k + i) (by omega) (by rw [pow_succ]; omega))
    rw [hR]
    congr 1
    rw [pow_succ]; omega

lemma evalBS_eq_evalBSSched (cost : ℝ → ℝ → ℝ) (r d lvl lo : ℕ) (p : ℕ → ℝ) :
    evalBS cost r d lo p = evalBSSched cost (fun _ => r) d lvl lo p := by
  induction d generalizing lvl lo with
  | zero => rfl
  | succ d ih =>
    simp only [evalBS, evalBSSched]
    rw [ih (lvl + 1) lo, ih (lvl + 1) (lo + 2 ^ d)]

lemma evalBS_cNeq_spineVec_aux {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) :
    ∀ (lo : ℕ) (p : ℕ → ℝ),
      (∀ i, 0 < i → i ≤ 2 ^ d → p (lo + i) = spineVec r d i) →
      evalBS cNeq r d lo p = spineU r d := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro lo p hp
    simp only [evalBS, spineU, pow_zero]
    have h1 : p (lo + 1) = 1 / 2 := by
      have := hp 1 (by omega) (by norm_num)
      simpa [spineVec] using this
    have h2 : p (lo + 1 + 1) = 1 := by
      have := hp 2 (by omega) (by norm_num)
      simpa [spineVec, show lo + 2 = lo + 1 + 1 by omega] using this
    rw [h1, h2, majProb_half hr]
    unfold cNeq
    ring
  | succ k hk ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    intro lo p hp
    set m : ℕ := 2 ^ (k' + 1)
    change majProb r (p (lo + m)) * evalBS cNeq r (k' + 1) lo p +
        (1 - majProb r (p (lo + m))) * evalBS cNeq r (k' + 1) (lo + m) p =
      majProb r ((r : ℝ) / ((r : ℝ) + 1) * spineU r (k' + 1)) *
          ((r : ℝ) / ((r : ℝ) + 1) * spineU r (k' + 1)) +
        (1 - majProb r ((r : ℝ) / ((r : ℝ) + 1) * spineU r (k' + 1))) * spineU r (k' + 1)
    have hpm : p (lo + m) = (r : ℝ) / ((r : ℝ) + 1) * spineU r (k' + 1) := by
      have hm_pos : 0 < m := by positivity
      have hm_le : m ≤ 2 ^ (k' + 2) := by simp only [m, pow_succ]; omega
      have h := hp m hm_pos hm_le
      rw [h]
      simp [spineVec, m]
    have hL : evalBS cNeq r (k' + 1) lo p = p (lo + m) := by
      rw [evalBS_eq_evalBSSched cNeq r (k' + 1) 0 lo p]
      apply evalBSSched_cNeq_all_zero_interior (by omega) (fun _ _ => hr)
      intro i hi0 him
      have h := hp i hi0 (by simp only [pow_succ] at him ⊢; omega)
      rw [h]
      simp [spineVec, him]
    have hR : evalBS cNeq r (k' + 1) (lo + m) p = spineU r (k' + 1) := by
      apply ih (lo + m) p
      intro i hi0 hi
      rw [add_assoc]
      have h := hp (m + i) (by omega) (by simp only [m, pow_succ]; omega)
      rw [h]
      change (if m + i < m then 0 else if m + i = m then _ else
        spineVec r (k' + 1) (m + i - m)) = spineVec r (k' + 1) i
      have hnotlt : ¬ m + i < m := by omega
      have hnoteq : ¬ m + i = m := by omega
      simp only [hnotlt, hnoteq, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hL, hR, hpm]

lemma evalBS_cNeq_spineVec {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) :
    evalBS cNeq r d 0 (spineVec r d) = spineU r d := by
  apply evalBS_cNeq_spineVec_aux hr hd 0 (spineVec r d)
  intro i _ _; simp

lemma one_sub_pow_mul_one_add_le_one (r : ℕ) {z : ℝ} (_hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (1 - z) ^ r * (1 + (r : ℝ) * z) ≤ 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : (1 - z) * (1 + ((r + 1 : ℕ) : ℝ) * z) ≤ 1 + (r : ℝ) * z := by
      push_cast
      nlinarith [sq_nonneg z]
    have hpow : 0 ≤ (1 - z) ^ r := pow_nonneg (by linarith) r
    calc (1 - z) ^ (r + 1) * (1 + ((r + 1 : ℕ) : ℝ) * z)
        = (1 - z) ^ r * ((1 - z) * (1 + ((r + 1 : ℕ) : ℝ) * z)) := by rw [pow_succ]; ring
      _ ≤ (1 - z) ^ r * (1 + (r : ℝ) * z) := mul_le_mul_of_nonneg_left hstep hpow
      _ ≤ 1 := ih

lemma spineU_inv_pow_ge {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) :
    (2 : ℝ) ^ r + ((d : ℝ) - 1) *
      ((Nat.choose (2 * r - 1) r : ℝ) * (1 / 2 : ℝ) ^ (r - 1) *
        ((r : ℝ) / ((r : ℝ) + 1)) ^ (r + 1)) ≤
      1 / (spineU r d) ^ r := by
  set cr : ℝ := (Nat.choose (2 * r - 1) r : ℝ) * (1 / 2 : ℝ) ^ (r - 1)
  set rAlpha : ℝ := cr * ((r : ℝ) / ((r : ℝ) + 1)) ^ (r + 1)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  induction d, hd using Nat.le_induction with
  | base =>
    simp only [spineU, Nat.cast_one, sub_self, zero_mul, add_zero]
    rw [one_div, one_div, inv_pow, inv_inv]
  | succ k hk ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hu := spineU_bounds hr (show 1 ≤ k' + 1 by omega)
    have hu' := spineU_bounds hr (show 1 ≤ k' + 2 by omega)
    set u := spineU r (k' + 1)
    set u' := spineU r (k' + 2)
    have hu_pos : 0 < u := hu.1
    have hu'_pos : 0 < u' := hu'.1
    set q := (r : ℝ) / ((r : ℝ) + 1) * u
    have hq0 : 0 ≤ q := by positivity
    have hqh : q ≤ 1 / 2 := by
      have hfrac : (r : ℝ) / ((r : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith [hu.2]
    have hu'_eq : u' = u * (1 - majProb r q / ((r : ℝ) + 1)) := by
      simp only [u', spineU, u, q]
      field_simp
      ring
    have hM_ge : cr * q ^ r ≤ majProb r q := majProb_ge_cr_mul_pow hr hq0 hqh
    have hcr_nn : 0 ≤ cr := by dsimp only [cr]; positivity
    have hrAlpha_nn : 0 ≤ rAlpha := by dsimp only [rAlpha]; positivity
    set z : ℝ := (rAlpha / (r : ℝ)) * u ^ r
    have hz_le_M : z ≤ majProb r q / ((r : ℝ) + 1) := by
      have hz_eq : z = cr * q ^ r / ((r : ℝ) + 1) := by
        simp only [z, rAlpha, q]
        rw [mul_pow, pow_succ]
        field_simp
      rw [hz_eq]
      exact div_le_div_of_nonneg_right hM_ge (by positivity)
    have hz0 : 0 ≤ z := by positivity
    have hM1 : majProb r q ≤ 1 := majProb_le_one hr hq0 (by linarith)
    have hz1 : z ≤ 1 := by
      have : majProb r q / ((r : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    have hu'_le : u' ≤ u * (1 - z) := by
      rw [hu'_eq]
      have : 1 - majProb r q / ((r : ℝ) + 1) ≤ 1 - z := by linarith
      exact mul_le_mul_of_nonneg_left this (le_of_lt hu_pos)
    have hpow_le : u' ^ r ≤ u ^ r * (1 - z) ^ r := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (le_of_lt hu'_pos) hu'_le r
    have hbern := one_sub_pow_mul_one_add_le_one r hz0 hz1
    have hkey : u' ^ r * (1 + (r : ℝ) * z) ≤ u ^ r := by
      calc u' ^ r * (1 + (r : ℝ) * z)
          ≤ (u ^ r * (1 - z) ^ r) * (1 + (r : ℝ) * z) :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ = u ^ r * ((1 - z) ^ r * (1 + (r : ℝ) * z)) := by ring
        _ ≤ u ^ r * 1 := mul_le_mul_of_nonneg_left hbern (by positivity)
        _ = u ^ r := mul_one _
    have hstep : 1 / u ^ r + rAlpha ≤ 1 / u' ^ r := by
      have hu_r : 0 < u ^ r := pow_pos hu_pos r
      have hu'_r : 0 < u' ^ r := pow_pos hu'_pos r
      have hdiv : (1 + (r : ℝ) * z) / u ^ r ≤ 1 / u' ^ r := by
        rw [div_le_div_iff₀ hu_r hu'_r]
        linarith
      have hlhs : (1 + (r : ℝ) * z) / u ^ r = 1 / u ^ r + rAlpha := by
        simp only [z]
        field_simp
      linarith
    have hcast : ((k' + 1 + 1 : ℕ) : ℝ) - 1 = (((k' + 1 : ℕ) : ℝ) - 1) + 1 := by
      push_cast; ring
    rw [hcast]
    nlinarith

lemma central_binom_ge_four_pow_div {r : ℕ} (hr : 1 ≤ r) :
    4 ^ r ≤ 2 * r * Nat.choose (2 * r) r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hrec : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
        2 * (2 * k + 1) * Nat.choose (2 * k) k := by
      have hfac1 : (2 * k + 2).choose (k + 1) * Nat.factorial (k + 1) * Nat.factorial (k + 1) =
          Nat.factorial (2 * k + 2) := by
        have := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * k + 2 by omega)
        rwa [show 2 * k + 2 - (k + 1) = k + 1 by omega] at this
      have hfac2 : (2 * k).choose k * Nat.factorial k * Nat.factorial k =
          Nat.factorial (2 * k) := by
        have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
        rwa [show 2 * k - k = k by omega] at this
      have hfac_rel : Nat.factorial (2 * k + 2) =
          (2 * k + 2) * (2 * k + 1) * Nat.factorial (2 * k) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; ring
      have hk1_fac : Nat.factorial (k + 1) = (k + 1) * Nat.factorial k := Nat.factorial_succ k
      have hpos : 0 < (k + 1) * Nat.factorial k * Nat.factorial k := by
        have := Nat.factorial_pos k; positivity
      have hmul_eq : ((k + 1) * (2 * k + 2).choose (k + 1)) *
            ((k + 1) * Nat.factorial k * Nat.factorial k) =
          (2 * (2 * k + 1) * (2 * k).choose k) *
            ((k + 1) * Nat.factorial k * Nat.factorial k) := by
        calc ((k + 1) * (2 * k + 2).choose (k + 1)) *
              ((k + 1) * Nat.factorial k * Nat.factorial k)
            = (2 * k + 2).choose (k + 1) * ((k + 1) * Nat.factorial k) *
                ((k + 1) * Nat.factorial k) := by ring
          _ = (2 * k + 2).choose (k + 1) * Nat.factorial (k + 1) *
                Nat.factorial (k + 1) := by rw [← hk1_fac]
          _ = Nat.factorial (2 * k + 2) := hfac1
          _ = (2 * k + 2) * (2 * k + 1) * Nat.factorial (2 * k) := hfac_rel
          _ = (2 * k + 2) * (2 * k + 1) *
                ((2 * k).choose k * Nat.factorial k * Nat.factorial k) := by rw [← hfac2]
          _ = (2 * (2 * k + 1) * (2 * k).choose k) *
                ((k + 1) * Nat.factorial k * Nat.factorial k) := by ring
      have heq := Nat.eq_of_mul_eq_mul_right hpos hmul_eq
      simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using heq
    calc 4 ^ (k + 1)
        = 4 * 4 ^ k := by rw [pow_succ]; ring
      _ ≤ 4 * (2 * k * Nat.choose (2 * k) k) := Nat.mul_le_mul_left 4 ih
      _ ≤ 4 * ((2 * k + 1) * Nat.choose (2 * k) k) := by
          gcongr; omega
      _ = 2 * (2 * (2 * k + 1) * Nat.choose (2 * k) k) := by ring
      _ = 2 * ((k + 1) * Nat.choose (2 * (k + 1)) (k + 1)) := by rw [← hrec]
      _ = 2 * (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) := by ring

lemma ratio_pow_ge_quarter {r : ℕ} (hr : 1 ≤ r) :
    (1 / 4 : ℝ) ≤ ((r : ℝ) / ((r : ℝ) + 1)) ^ (r + 1) := by
  by_cases h1 : r = 1
  · subst h1; norm_num
  · by_cases h2 : r = 2
    · subst h2; norm_num
    · have hr3 : 3 ≤ r := by omega
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hinv : (((r : ℝ) + 1) / (r : ℝ)) ^ (r + 1) ≤ 4 := by
        have hbase : ((r : ℝ) + 1) / (r : ℝ) = 1 + 1 / (r : ℝ) := by field_simp
        rw [hbase, pow_succ]
        have hstep1 : (1 + 1 / (r : ℝ)) ^ r ≤ Real.exp 1 := by
          have hexp : 1 + 1 / (r : ℝ) ≤ Real.exp (1 / (r : ℝ)) := by
            linarith [Real.add_one_le_exp (1 / (r : ℝ))]
          calc (1 + 1 / (r : ℝ)) ^ r
              ≤ (Real.exp (1 / (r : ℝ))) ^ r :=
                pow_le_pow_left₀ (by positivity) hexp r
            _ = Real.exp ((r : ℝ) * (1 / (r : ℝ))) := by rw [← Real.exp_nat_mul]
            _ = Real.exp 1 := by congr 1; field_simp
        have hstep2 : 1 + 1 / (r : ℝ) ≤ 4 / 3 := by
          have hr3' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
          have : 1 / (r : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hr3'
          linarith
        have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
        have hpow_nn : 0 ≤ (1 + 1 / (r : ℝ)) ^ r := by positivity
        nlinarith [Real.exp_pos (1 : ℝ)]
      have hpos : 0 < ((r : ℝ) / ((r : ℝ) + 1)) ^ (r + 1) := by positivity
      have hprod : ((r : ℝ) / ((r : ℝ) + 1)) ^ (r + 1) * (((r : ℝ) + 1) / (r : ℝ)) ^ (r + 1) = 1 := by
        rw [← mul_pow]
        have : (r : ℝ) / ((r : ℝ) + 1) * (((r : ℝ) + 1) / (r : ℝ)) = 1 := by field_simp
        rw [this, one_pow]
      nlinarith

lemma rAlpha_ge_two_pow_div {r : ℕ} (hr : 1 ≤ r) :
    (2 : ℝ) ^ r / (8 * (r : ℝ)) ≤
      (Nat.choose (2 * r - 1) r : ℝ) * (1 / 2 : ℝ) ^ (r - 1) *
        ((r : ℝ) / ((r : ℝ) + 1)) ^ (r + 1) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hmid : (2 * r).choose r = 2 * (2 * r - 1).choose r := by
    have hsym : (2 * r - 1).choose (r - 1) = (2 * r - 1).choose r := by
      have h := Nat.choose_symm (show r - 1 ≤ 2 * r - 1 by omega)
      rw [show 2 * r - 1 - (r - 1) = r by omega] at h
      exact h.symm
    have h2r : 2 * r = (2 * r - 1) + 1 := by omega
    have hr1 : r = (r - 1) + 1 := by omega
    conv_lhs => rw [h2r, hr1, Nat.choose_succ_succ]
    rw [Nat.succ_eq_add_one, ← hr1, hsym]; omega
  have hbinom_nat := central_binom_ge_four_pow_div hr
  have hbinom : (4 : ℝ) ^ r ≤ 2 * (r : ℝ) * (2 * (Nat.choose (2 * r - 1) r : ℝ)) := by
    have : 4 ^ r ≤ 2 * r * (2 * (2 * r - 1).choose r) := by rwa [← hmid]
    exact_mod_cast this
  have hcr : (2 : ℝ) ^ r / (2 * (r : ℝ)) ≤
      (Nat.choose (2 * r - 1) r : ℝ) * (1 / 2 : ℝ) ^ (r - 1) := by
    rw [div_le_iff₀ (by positivity)]
    have h4 : (4 : ℝ) ^ r = (2 : ℝ) ^ r * (2 : ℝ) ^ r := by
      rw [← mul_pow]; norm_num
    have h2pow : (2 : ℝ) ^ r * (1 / 2 : ℝ) ^ (r - 1) = 2 := by
      conv_lhs => arg 1; rw [show r = (r - 1) + 1 by omega, pow_succ]
      rw [mul_assoc, mul_comm (2 : ℝ), ← mul_assoc, ← mul_pow]
      norm_num
    have hmul : (2 : ℝ) ^ r * (2 : ℝ) ^ r ≤
        (Nat.choose (2 * r - 1) r : ℝ) * (1 / 2 : ℝ) ^ (r - 1) * (2 * (r : ℝ)) * (2 : ℝ) ^ r := by
      have heq : (Nat.choose (2 * r - 1) r : ℝ) * (1 / 2 : ℝ) ^ (r - 1) *
          (2 * (r : ℝ)) * (2 : ℝ) ^ r =
          2 * (r : ℝ) * (2 * (Nat.choose (2 * r - 1) r : ℝ)) := by
        calc (Nat.choose (2 * r - 1) r : ℝ) * (1 / 2 : ℝ) ^ (r - 1) *
              (2 * (r : ℝ)) * (2 : ℝ) ^ r
            = (Nat.choose (2 * r - 1) r : ℝ) * (2 * (r : ℝ)) *
                ((2 : ℝ) ^ r * (1 / 2 : ℝ) ^ (r - 1)) := by ring
          _ = (Nat.choose (2 * r - 1) r : ℝ) * (2 * (r : ℝ)) * 2 := by rw [h2pow]
          _ = 2 * (r : ℝ) * (2 * (Nat.choose (2 * r - 1) r : ℝ)) := by ring
      rw [heq, ← h4]
      exact hbinom
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    nlinarith
  have hrat := ratio_pow_ge_quarter hr
  calc (2 : ℝ) ^ r / (8 * (r : ℝ))
      = ((2 : ℝ) ^ r / (2 * (r : ℝ))) * (1 / 4 : ℝ) := by ring
    _ ≤ ((Nat.choose (2 * r - 1) r : ℝ) * (1 / 2 : ℝ) ^ (r - 1)) *
          ((r : ℝ) / ((r : ℝ) + 1)) ^ (r + 1) :=
        mul_le_mul hcr hrat (by norm_num) (by positivity)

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
  intro rAlpha
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp : IsProverVec (2 ^ d) 0 1 (spineVec r d) := isProverVec_spineVec hr
  have hdir_le_neq : evalBS cDir r d 0 (spineVec r d) ≤ evalBS cNeq r d 0 (spineVec r d) :=
    evalBS_cDir_le_cNeq hr (fun i hi => by simpa using hp.1 i hi)
  have heval : evalBS cNeq r d 0 (spineVec r d) = spineU r d := evalBS_cNeq_spineVec hr hd
  have hu := spineU_bounds hr hd
  have hinv := spineU_inv_pow_ge hr hd
  have hA_pos : 0 < (2 : ℝ) ^ r + ((d : ℝ) - 1) * rAlpha := by
    have : 0 ≤ ((d : ℝ) - 1) * rAlpha := mul_nonneg (by linarith) (by positivity)
    have : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    linarith
  have hub1 : spineU r d ≤ ((2 : ℝ) ^ r + ((d : ℝ) - 1) * rAlpha) ^ (-(1 / (r : ℝ))) := by
    have hexp_np : -(1 / (r : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
    have hpow_le := Real.rpow_le_rpow_of_nonpos hA_pos hinv hexp_np
    have hu_pos : 0 < spineU r d := hu.1
    have hrhs : (1 / spineU r d ^ r) ^ (-(1 / (r : ℝ))) = spineU r d := by
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hu_pos)]
      have hc : (r : ℝ) * (1 / (r : ℝ)) = 1 := by field_simp
      rw [hc, Real.rpow_one]
    linarith
  have hrAlpha_lb : (2 : ℝ) ^ r / (8 * (r : ℝ)) ≤ rAlpha := rAlpha_ge_two_pow_div hr
  have hden_ge : (2 : ℝ) ^ r * (1 + ((d : ℝ) - 1) / (8 * (r : ℝ))) ≤
      (2 : ℝ) ^ r + ((d : ℝ) - 1) * rAlpha := by
    have heq : (2 : ℝ) ^ r * (1 + ((d : ℝ) - 1) / (8 * (r : ℝ))) =
        (2 : ℝ) ^ r + ((d : ℝ) - 1) * ((2 : ℝ) ^ r / (8 * (r : ℝ))) := by ring
    rw [heq]
    nlinarith
  have hB_pos : 0 < (2 : ℝ) ^ r * (1 + ((d : ℝ) - 1) / (8 * (r : ℝ))) := by
    have h1 : 0 ≤ ((d : ℝ) - 1) / (8 * (r : ℝ)) := div_nonneg (by linarith) (by positivity)
    have h2 : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    nlinarith
  have hub2 : ((2 : ℝ) ^ r + ((d : ℝ) - 1) * rAlpha) ^ (-(1 / (r : ℝ))) ≤
      (1 / 2 : ℝ) * (1 + ((d : ℝ) - 1) / (8 * (r : ℝ))) ^ (-(1 / (r : ℝ))) := by
    have hexp_np : -(1 / (r : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
    have hstep := Real.rpow_le_rpow_of_nonpos hB_pos hden_ge hexp_np
    have hlhs : ((2 : ℝ) ^ r * (1 + ((d : ℝ) - 1) / (8 * (r : ℝ)))) ^ (-(1 / (r : ℝ))) =
        (1 / 2 : ℝ) * (1 + ((d : ℝ) - 1) / (8 * (r : ℝ))) ^ (-(1 / (r : ℝ))) := by
      have h1 : 0 ≤ 1 + ((d : ℝ) - 1) / (8 * (r : ℝ)) := by
        have : 0 ≤ ((d : ℝ) - 1) / (8 * (r : ℝ)) := div_nonneg (by linarith) (by positivity)
        linarith
      rw [Real.mul_rpow (by positivity) h1]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have hc : (r : ℝ) * -(1 / (r : ℝ)) = -1 := by field_simp
      rw [hc, Real.rpow_neg_one]
      norm_num
    linarith
  have hmin1 := minimaxBS_cDir_le_cNeq hr (d := d) (a := 0) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmin_mid : minimaxBS cNeq r d 0 1 ≤
      ((2 : ℝ) ^ r + ((d : ℝ) - 1) * rAlpha) ^ (-(1 / (r : ℝ))) :=
    le_trans (minimaxBS_le_cNeq hr hp) (by rw [heval]; exact hub1)
  have hmin2 : minimaxBS cNeq r d 0 1 ≤
      (1 / 2 : ℝ) * (1 + ((d : ℝ) - 1) / (8 * (r : ℝ))) ^ (-(1 / (r : ℝ))) :=
    le_trans hmin_mid hub2
  exact ⟨spineVec r d, hp, hdir_le_neq, by rwa [heval], hub2, hmin1, hmin_mid, hmin2⟩

lemma isProverVec_constSpineVec {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (d : ℕ) :
    IsProverVec (2 ^ d) 0 1 (constSpineVec x d) := by
  induction d with
  | zero =>
    refine ⟨fun i _ => ?_, by simp [constSpineVec], by simp [constSpineVec]⟩
    by_cases h0 : i = 0 <;> simp [constSpineVec, h0]
  | succ d ih =>
    cases d with
    | zero =>
      refine ⟨fun i _ => ?_, by simp [constSpineVec], by simp [constSpineVec]⟩
      by_cases h0 : i = 0
      · simp [constSpineVec, h0]
      · by_cases h1 : i = 1
        · simp [constSpineVec, h1]; norm_num
        · simp [constSpineVec, h0, h1]
    | succ d' =>
      set m := 2 ^ (d' + 1)
      have hm_pos : 0 < m := by positivity
      refine ⟨fun i hi => ?_, ?_, ?_⟩
      · simp only [constSpineVec]
        split_ifs with hlt heq
        · norm_num
        · exact ⟨hx0, hx1⟩
        · exact ih.1 (i - m) (by rw [pow_succ] at hi; omega)
      · change (if 0 < m then 0 else _) = 0
        simp [hm_pos]
      · change (if 2 ^ (d' + 2) < m then 0 else if 2 ^ (d' + 2) = m then x else
          constSpineVec x (d' + 1) (2 ^ (d' + 2) - m)) = 1
        have hnotlt : ¬ 2 ^ (d' + 2) < m := by simp only [m, pow_succ]; omega
        have hnoteq : ¬ 2 ^ (d' + 2) = m := by simp only [m, pow_succ]; omega
        simp only [hnotlt, hnoteq, ↓reduceIte]
        have hsub : 2 ^ (d' + 2) - m = 2 ^ (d' + 1) := by simp only [m, pow_succ]; omega
        rw [hsub]
        exact ih.2.2

lemma evalBSSched_cNeq_constSpineVec_aux (rSched : ℕ → ℕ) (x : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    ∀ (lvl lo : ℕ) (p : ℕ → ℝ),
      (∀ j < d, 1 ≤ rSched (lvl + j)) →
      (∀ i, 0 < i → i ≤ 2 ^ d → p (lo + i) = constSpineVec x d i) →
      evalBSSched cNeq rSched d lvl lo p =
        x + (1 / 2 - x) * ∏ j ∈ Finset.range (d - 1), (1 - majProb (rSched (lvl + j)) x) := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro lvl lo p hr hp
    simp only [evalBSSched, pow_zero, Nat.sub_self, Finset.range_zero, Finset.prod_empty, mul_one]
    have h1 : p (lo + 1) = 1 / 2 := by
      have := hp 1 (by omega) (by norm_num); simpa [constSpineVec] using this
    have h2 : p (lo + 1 + 1) = 1 := by
      have := hp 2 (by omega) (by norm_num)
      simpa [constSpineVec, show lo + 2 = lo + 1 + 1 by omega] using this
    have hr0 : 1 ≤ rSched lvl := by simpa using hr 0 (by omega)
    rw [h1, h2, majProb_half hr0]
    unfold cNeq
    ring
  | succ k hk ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    intro lvl lo p hr hp
    set m : ℕ := 2 ^ (k' + 1)
    change majProb (rSched lvl) (p (lo + m)) * evalBSSched cNeq rSched (k' + 1) (lvl + 1) lo p +
        (1 - majProb (rSched lvl) (p (lo + m))) *
          evalBSSched cNeq rSched (k' + 1) (lvl + 1) (lo + m) p =
      x + (1 / 2 - x) *
        ∏ j ∈ Finset.range (k' + 1 + 1 - 1), (1 - majProb (rSched (lvl + j)) x)
    have hpm : p (lo + m) = x := by
      have hm_pos : 0 < m := by positivity
      have hm_le : m ≤ 2 ^ (k' + 2) := by simp only [m, pow_succ]; omega
      have h := hp m hm_pos hm_le
      rw [h]; simp [constSpineVec, m]
    have hL : evalBSSched cNeq rSched (k' + 1) (lvl + 1) lo p = x := by
      rw [← hpm]
      apply evalBSSched_cNeq_all_zero_interior (by omega)
        (fun j hj => by rw [show lvl + 1 + j = lvl + (j + 1) by omega]; exact hr (j + 1) (by omega))
      intro i hi0 him
      have h := hp i hi0 (by simp only [pow_succ] at him ⊢; omega)
      rw [h]; simp [constSpineVec, him]
    have hR : evalBSSched cNeq rSched (k' + 1) (lvl + 1) (lo + m) p =
        x + (1 / 2 - x) *
          ∏ j ∈ Finset.range k', (1 - majProb (rSched (lvl + 1 + j)) x) := by
      have h := ih (lvl + 1) (lo + m) p
        (fun j hj => by rw [show lvl + 1 + j = lvl + (j + 1) by omega]; exact hr (j + 1) (by omega))
        (fun i hi0 hi => by
          rw [add_assoc]
          have h' := hp (m + i) (by omega) (by simp only [m, pow_succ]; omega)
          rw [h']
          change (if m + i < m then 0 else if m + i = m then x else
            constSpineVec x (k' + 1) (m + i - m)) = constSpineVec x (k' + 1) i
          have hnotlt : ¬ m + i < m := by omega
          have hnoteq : ¬ m + i = m := by omega
          simp only [hnotlt, hnoteq, ↓reduceIte, Nat.add_sub_cancel_left])
      simpa only [Nat.add_sub_cancel] using h
    rw [hL, hR, hpm]
    have hprod : ∏ j ∈ Finset.range (k' + 1), (1 - majProb (rSched (lvl + j)) x) =
        (1 - majProb (rSched lvl) x) *
          ∏ j ∈ Finset.range k', (1 - majProb (rSched (lvl + 1 + j)) x) := by
      rw [Finset.prod_range_succ']
      simp only [add_zero]
      rw [mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      rw [show lvl + (j + 1) = lvl + 1 + j by omega]
    simp only [Nat.add_sub_cancel]
    rw [hprod]
    ring

lemma evalBSSched_cNeq_constSpineVec_le {d : ℕ} (hd : 2 ≤ d)
    {rSched : ℕ → ℕ} (hr : ∀ j < d, 1 ≤ rSched j) {Q : ℝ} (hQ_pos : 0 < Q)
    (hbudget : (∑ j ∈ Finset.range d, ((2 * rSched j - 1 : ℕ) : ℝ)) ≤ Q)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 4) :
    evalBSSched cNeq rSched d 0 0 (constSpineVec x d) ≤
      x + (1 / 2 - x) * Real.exp (- ((d / 2 : ℕ) : ℝ) * x ^ (2 * Q / (d : ℝ))) := by
  classical
  have heval := evalBSSched_cNeq_constSpineVec_aux rSched x (by omega : 1 ≤ d) 0 0
    (constSpineVec x d) (by simpa using hr) (fun i _ _ => by simp)
  simp only [zero_add] at heval
  rw [heval]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let cheap : Finset ℕ := (Finset.range (d - 1)).filter
    (fun j => ((2 * rSched j - 1 : ℕ) : ℝ) ≤ 2 * Q / (d : ℝ))
  let expSet : Finset ℕ := (Finset.range (d - 1)).filter
    (fun j => ¬ (((2 * rSched j - 1 : ℕ) : ℝ) ≤ 2 * Q / (d : ℝ)))
  have hexp_card_lt : 2 * expSet.card < d := by
    by_cases h0 : expSet.card = 0
    · omega
    · have hexp_pos : (0 : ℝ) < (expSet.card : ℝ) := by exact_mod_cast (by omega : 0 < expSet.card)
      have hsub : expSet ⊆ Finset.range d := by
        intro j hj
        have := (Finset.mem_filter.mp hj).1
        simp only [Finset.mem_range] at this ⊢
        omega
      have hsum_gt : (expSet.card : ℝ) * (2 * Q / (d : ℝ)) <
          ∑ j ∈ expSet, ((2 * rSched j - 1 : ℕ) : ℝ) := by
        have hlt : ∀ j ∈ expSet, 2 * Q / (d : ℝ) < ((2 * rSched j - 1 : ℕ) : ℝ) := by
          intro j hj
          exact lt_of_not_ge (Finset.mem_filter.mp hj).2
        have hne : expSet.Nonempty := Finset.card_pos.mp (by omega)
        calc (expSet.card : ℝ) * (2 * Q / (d : ℝ))
            = ∑ _j ∈ expSet, (2 * Q / (d : ℝ)) := by simp
          _ < ∑ j ∈ expSet, ((2 * rSched j - 1 : ℕ) : ℝ) := Finset.sum_lt_sum_of_nonempty hne hlt
      have hsum_le : ∑ j ∈ expSet, ((2 * rSched j - 1 : ℕ) : ℝ) ≤ Q :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) hbudget
      have hstrict : (expSet.card : ℝ) * (2 * Q / (d : ℝ)) < Q := lt_of_lt_of_le hsum_gt hsum_le
      have h2h : (2 * (expSet.card : ℝ)) < (d : ℝ) := by
        have : (expSet.card : ℝ) * (2 * Q) < Q * (d : ℝ) := by
          rwa [mul_div_assoc', div_lt_iff₀ hd_pos] at hstrict
        nlinarith
      exact_mod_cast h2h
  have hpart : cheap.card + expSet.card = d - 1 := by
    have htot := Finset.sum_filter_add_sum_filter_not (s := Finset.range (d - 1))
      (p := fun j => ((2 * rSched j - 1 : ℕ) : ℝ) ≤ 2 * Q / (d : ℝ)) (f := fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range] at htot
    exact htot
  have hcheap_ge : d / 2 ≤ cheap.card := by omega
  have hprod_le_helper : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
      (∀ j ∈ s, 0 ≤ f j) → (∀ j ∈ s, f j ≤ g j) →
      ∏ j ∈ s, f j ≤ ∏ j ∈ s, g j := by
    intro s f g hf hfg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hfs : 0 ≤ ∏ j ∈ s, f j :=
        Finset.prod_nonneg (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have hih : ∏ j ∈ s, f j ≤ ∏ j ∈ s, g j :=
        ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (fun j hj => hfg j (Finset.mem_insert_of_mem hj))
      exact mul_le_mul hga hih hfs (le_trans hfa hga)
  have hprod_le : ∏ j ∈ Finset.range (d - 1), (1 - majProb (rSched j) x) ≤
      Real.exp (- ((d / 2 : ℕ) : ℝ) * x ^ (2 * Q / (d : ℝ))) := by
    have hsplit : ∏ j ∈ Finset.range (d - 1), (1 - majProb (rSched j) x) ≤
        ∏ j ∈ cheap, (1 - majProb (rSched j) x) := by
      have hfac := (Finset.prod_filter_mul_prod_filter_not (s := Finset.range (d - 1))
        (p := fun j => ((2 * rSched j - 1 : ℕ) : ℝ) ≤ 2 * Q / (d : ℝ))
        (f := fun j => 1 - majProb (rSched j) x)).symm
      rw [hfac]
      have hcheap_nn : 0 ≤ ∏ j ∈ cheap, (1 - majProb (rSched j) x) := by
        apply Finset.prod_nonneg
        intro j hj
        have hjd : j < d := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
        have := majProb_le_one (hr j hjd) (le_of_lt hx0) (by linarith)
        linarith
      have hexp_le1 : ∏ j ∈ expSet, (1 - majProb (rSched j) x) ≤ 1 := by
        calc ∏ j ∈ expSet, (1 - majProb (rSched j) x)
            ≤ ∏ _j ∈ expSet, (1 : ℝ) := by
              apply hprod_le_helper
              · intro j hj
                have hjd : j < d := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
                have := majProb_le_one (hr j hjd) (le_of_lt hx0) (by linarith)
                linarith
              · intro j _
                have := majProb_nonneg (r := rSched j) (le_of_lt hx0) (by linarith)
                linarith
          _ = 1 := by simp
      change (∏ j ∈ cheap, (1 - majProb (rSched j) x)) *
          (∏ j ∈ expSet, (1 - majProb (rSched j) x)) ≤ _
      nlinarith
    have hterm_le : ∏ j ∈ cheap, (1 - majProb (rSched j) x) ≤
        ∏ _j ∈ cheap, Real.exp (- x ^ (2 * Q / (d : ℝ))) := by
      apply hprod_le_helper
      · intro j hj
        have hjd : j < d := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
        have := majProb_le_one (hr j hjd) (le_of_lt hx0) (by linarith)
        linarith
      · intro j hj
        have hjd : j < d := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
        have hkj : ((2 * rSched j - 1 : ℕ) : ℝ) ≤ 2 * Q / (d : ℝ) := (Finset.mem_filter.mp hj).2
        have hpow_ge : x ^ (2 * Q / (d : ℝ)) ≤ x ^ (2 * rSched j - 1) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hx0 (by linarith) hkj
        have hM_ge : x ^ (2 * Q / (d : ℝ)) ≤ majProb (rSched j) x :=
          le_trans hpow_ge (majProb_ge_pow (hr j hjd) (le_of_lt hx0) (by linarith))
        have hexp := Real.add_one_le_exp (- x ^ (2 * Q / (d : ℝ)))
        linarith
    have hprod_exp : ∏ _j ∈ cheap, Real.exp (- x ^ (2 * Q / (d : ℝ))) =
        Real.exp (- (cheap.card : ℝ) * x ^ (2 * Q / (d : ℝ))) := by
      rw [Finset.prod_const, ← Real.exp_nat_mul]
      congr 1; ring
    have hmono_exp : Real.exp (- (cheap.card : ℝ) * x ^ (2 * Q / (d : ℝ))) ≤
        Real.exp (- ((d / 2 : ℕ) : ℝ) * x ^ (2 * Q / (d : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hcast : ((d / 2 : ℕ) : ℝ) ≤ (cheap.card : ℝ) := by exact_mod_cast hcheap_ge
      have hxp : 0 ≤ x ^ (2 * Q / (d : ℝ)) := Real.rpow_nonneg (le_of_lt hx0) _
      nlinarith
    exact le_trans hsplit (le_trans hterm_le (by rw [hprod_exp]; exact hmono_exp))
  nlinarith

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
  set x : ℝ := c / 2
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 4 := by dsimp only [x]; linarith
  have hp := isProverVec_constSpineVec (le_of_lt hx0) (by linarith) d
  have hgar := hguarantee (constSpineVec x d) hp
  set E : ℝ := Real.exp (- ((d / 2 : ℕ) : ℝ) * x ^ (2 * Q / (d : ℝ)))
  have hmix_le : ∑ i : Fin m, w i * evalBSSched cNeq (rSched i) d 0 0 (constSpineVec x d) ≤
      x + (1 / 2 - x) * E := by
    calc ∑ i : Fin m, w i * evalBSSched cNeq (rSched i) d 0 0 (constSpineVec x d)
        ≤ ∑ i : Fin m, w i * (x + (1 / 2 - x) * E) := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_left
            (evalBSSched_cNeq_constSpineVec_le hd (hr i) hQ (hbudget i) hx0 hx1) (hw.1 i)
      _ = (∑ i : Fin m, w i) * (x + (1 / 2 - x) * E) := by rw [← Finset.sum_mul]
      _ = x + (1 / 2 - x) * E := by rw [hw.2, one_mul]
  have hE_pos : 0 < E := Real.exp_pos _
  have hx_eq : x = c / 2 := rfl
  have hc_le_E : c ≤ E := by rw [hx_eq] at hmix_le; nlinarith
  have hlog1 : Real.log c ≤ - ((d / 2 : ℕ) : ℝ) * x ^ (2 * Q / (d : ℝ)) := by
    have h := Real.log_le_log hc0 hc_le_E
    rwa [Real.log_exp] at h
  have hlog_inv : Real.log (1 / c) = - Real.log c := by
    rw [one_div, Real.log_inv]
  have hprod_le : ((d / 2 : ℕ) : ℝ) * x ^ (2 * Q / (d : ℝ)) ≤ Real.log (1 / c) := by
    linarith
  have hd2_pos : (0 : ℝ) < ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d / 2)
  have hxp_pos : 0 < x ^ (2 * Q / (d : ℝ)) := Real.rpow_pos_of_pos hx0 _
  have hlog_c_pos : 0 < Real.log (1 / c) := by
    apply Real.log_pos
    rw [one_lt_div hc0]
    linarith
  have hlog2 : Real.log (((d / 2 : ℕ) : ℝ) * x ^ (2 * Q / (d : ℝ))) ≤
      Real.log (Real.log (1 / c)) :=
    Real.log_le_log (mul_pos hd2_pos hxp_pos) hprod_le
  rw [Real.log_mul (ne_of_gt hd2_pos) (ne_of_gt hxp_pos), Real.log_rpow hx0] at hlog2
  have hlog_x : Real.log x = - Real.log (2 / c) := by
    have : x = (2 / c)⁻¹ := by simp only [x]; field_simp
    rw [this, Real.log_inv]
  rw [hlog_x] at hlog2
  have hlog_2c_pos : 0 < Real.log (2 / c) := by
    apply Real.log_pos
    rw [one_lt_div hc0]
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hmul : Real.log ((d / 2 : ℕ) : ℝ) - Real.log (Real.log (1 / c)) ≤
      (2 * Q / (d : ℝ)) * Real.log (2 / c) := by linarith
  have hden_pos : 0 < 2 * Real.log (2 / c) := by linarith
  calc ((d : ℝ) / (2 * Real.log (2 / c))) *
        (Real.log ((d / 2 : ℕ) : ℝ) - Real.log (Real.log (1 / c)))
      ≤ ((d : ℝ) / (2 * Real.log (2 / c))) * ((2 * Q / (d : ℝ)) * Real.log (2 / c)) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = Q := by field_simp

/-- **Theorem 2.1(5b) (`O(log N log log N)` Matching Upper Bound)**: For every `d ≥ 1`,
setting uniform `r = max 1 (Nat.clog 2 d)` guarantees `minimaxBS cDir r d 0 1 ≥ 1 / 32`
and `minimaxBS cNeq r d 0 1 ≥ 1 / 32`. -/
theorem loglog_schedule_achieves_const {d : ℕ} (hd : 1 ≤ d) :
    let r := max 1 (Nat.clog 2 d)
    1 / 32 ≤ minimaxBS cDir r d 0 1 ∧ 1 / 32 ≤ minimaxBS cNeq r d 0 1 := by
  intro r
  have hr : 1 ≤ r := le_max_left 1 _
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_le_pow : d ≤ 2 ^ r := by
    have hclog : d ≤ 2 ^ Nat.clog 2 d := Nat.le_pow_clog (by norm_num) d
    exact le_trans hclog (Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _))
  have hd_le_real : (d : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hd_le_pow
  have hrpow : (1 / 2 : ℝ) ≤ (d : ℝ) ^ (-(1 / (r : ℝ))) := by
    have hexp_np : -(1 / (r : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
    have h := Real.rpow_le_rpow_of_nonpos hd_pos hd_le_real hexp_np
    have h2 : ((2 : ℝ) ^ r) ^ (-(1 / (r : ℝ))) = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have hc : (r : ℝ) * -(1 / (r : ℝ)) = -1 := by field_simp
      rw [hc, Real.rpow_neg_one]
      norm_num
    linarith
  obtain ⟨p, hp⟩ := proverVec_exists d (by norm_num : (0 : ℝ) ≤ 0) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
  have hrad := (evalBS_radon_lower_bound hr hd (a := 0) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp).2.2
  have hdir : 1 / 32 ≤ minimaxBS cDir r d 0 1 := by linarith [hrad.1, hrad.2.1]
  exact ⟨hdir, le_trans hdir hrad.2.2⟩

end CrossExamDebateCollapse
