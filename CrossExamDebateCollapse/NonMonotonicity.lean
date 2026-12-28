/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CrossExamDebateCollapse.BellmanCollapse
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample-Size Non-Monotonicity Paradox and Depth Reversal (`CrossExamDebateCollapse.NonMonotonicity`)

Proves Theorem 2.2:
- `threshold_binary_search_eq_quarter` (Theorem 2.2(1)): for every `d ≥ 2`, exact-threshold
  binary search has infimal directed catch `minimaxBSThresh cDir tie d 0 1 = 1 / 4` under any
  tie-breaking rule `tie : ℕ → ℕ → [0, 1]`, and `minimaxBS cDir r d 0 1 → 1 / 4` as `r → ∞`.
- `d2_uniform_nonmonotonicity_paradox` (Theorem 2.2(2)): `minimaxBS cDir 1 2 0 1 = 1 / 3`, and the
  single vector `p = (0, 3/8, 1/2, 5/8, 1)` satisfies, for every `r ≥ 2`,
  `1 / 4 < minimaxBS cDir r 2 0 1 ≤ evalBS cDir r 2 0 p ≤ 1361 / 4096 < 1 / 3`.
  The vector `p` gives the upper bound. The strict lower bound is proved over all valid prover
  vectors at each fixed `r`, with a margin that depends on `r`.
- `d4_depth_reversal_witness` (Theorem 2.2(3)): explicit rational depth-4 vector witnessing
  `minimaxBS cDir 1 4 0 1 ≤ 32657 / 131072 < 1 / 4`.
-/

@[expose] public section

namespace CrossExamDebateCollapse

lemma evalBSThresh_cDir_nonneg {tie : ℕ → ℕ → ℝ}
    (htie : ∀ d lo, 0 ≤ tie d lo ∧ tie d lo ≤ 1)
    {d lo : ℕ} {p : ℕ → ℝ} (hp : ∀ i ≤ 2 ^ d, 0 ≤ p (lo + i) ∧ p (lo + i) ≤ 1) :
    0 ≤ evalBSThresh cDir tie d lo p := by
  induction d generalizing lo with
  | zero =>
    simp only [evalBSThresh]
    have h0 := hp 0 (by simp)
    have h1 := hp 1 (by simp)
    simp only [add_zero] at h0
    exact cDir_nonneg h0.2 h1.1
  | succ d ih =>
    simp only [evalBSThresh]
    have hL : 0 ≤ evalBSThresh cDir tie d lo p :=
      ih (fun i hi => hp i (by rw [pow_succ]; omega))
    have hR : 0 ≤ evalBSThresh cDir tie d (lo + 2 ^ d) p :=
      ih (fun i hi => by rw [add_assoc]; exact hp (2 ^ d + i) (by rw [pow_succ]; omega))
    have ht := htie d lo
    split_ifs <;> nlinarith

lemma evalBSThresh_cDir_ge_quarter {tie : ℕ → ℕ → ℝ}
    (htie : ∀ d lo, 0 ≤ tie d lo ∧ tie d lo ≤ 1)
    {d lo : ℕ} {p : ℕ → ℝ}
    (hlo : p lo ≤ 1 / 2) (hhi : 1 / 2 ≤ p (lo + 2 ^ d)) :
    1 / 4 ≤ evalBSThresh cDir tie d lo p := by
  induction d generalizing lo with
  | zero =>
    simp only [evalBSThresh, pow_zero] at hhi ⊢
    unfold cDir
    nlinarith
  | succ d ih =>
    simp only [evalBSThresh]
    have hhi' : 1 / 2 ≤ p (lo + 2 ^ d + 2 ^ d) := by
      rwa [show lo + 2 ^ d + 2 ^ d = lo + 2 ^ (d + 1) by rw [pow_succ]; omega]
    split_ifs with hgt hlt
    · have hL := ih hlo (le_of_lt hgt)
      linarith
    · have hR := ih (le_of_lt hlt) hhi'
      linarith
    · have heq : p (lo + 2 ^ d) = 1 / 2 := by linarith
      have hL := ih hlo (by linarith)
      have hR := ih (by linarith) hhi'
      have ht := htie d lo
      nlinarith

/-- Near-threshold witness on `{0, ..., 2^d}`: `p 0 = 0`, `p 1 = 1/2 - δ`,
`p i = 1/2 + δ` for `2 ≤ i < 2^d`, and `p (2^d) = 1`. -/
noncomputable def threshWitness (d : ℕ) (δ : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0
  else if i = 1 then 1 / 2 - δ
  else if i < 2 ^ d then 1 / 2 + δ
  else 1

lemma isProverVec_threshWitness {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    IsProverVec (2 ^ d) 0 1 (threshWitness d δ) := by
  have h2d : 4 ≤ 2 ^ d := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  refine ⟨fun i _ => ?_, by simp [threshWitness], ?_⟩
  · unfold threshWitness
    split_ifs <;> constructor <;> linarith
  · unfold threshWitness
    have h0 : 2 ^ d ≠ 0 := by omega
    have h1 : 2 ^ d ≠ 1 := by omega
    have hlt : ¬ 2 ^ d < 2 ^ d := Nat.lt_irrefl _
    simp only [h0, h1, hlt, ↓reduceIte]

lemma evalBSThresh_cDir_near_thresh {tie : ℕ → ℕ → ℝ} {d : ℕ} (hd : 2 ≤ d)
    {δ : ℝ} (hδ0 : 0 < δ) {p : ℕ → ℝ}
    (hp1 : p 1 = 1 / 2 - δ) (hp2 : ∀ i, 2 ≤ i → i < 2 ^ d → p i = 1 / 2 + δ) :
    evalBSThresh cDir tie d 0 p = (1 / 2 + δ) ^ 2 := by
  induction d, hd using Nat.le_induction with
  | base =>
    have h2 : p 2 = 1 / 2 + δ := hp2 2 le_rfl (by norm_num)
    simp only [evalBSThresh, zero_add, pow_one, pow_zero]
    rw [h2]
    have hgt : 1 / 2 + δ > 1 / 2 := by linarith
    simp only [hgt, ↓reduceIte, one_mul, sub_self, zero_mul, add_zero]
    rw [hp1]
    have hng : ¬ (1 / 2 - δ > 1 / 2) := by linarith
    have hlt : 1 / 2 - δ < 1 / 2 := by linarith
    simp only [hng, hlt, ↓reduceIte, zero_mul, zero_add, sub_zero, one_mul]
    unfold cDir
    ring
  | succ k hk ih =>
    simp only [evalBSThresh, zero_add]
    have h2k_ge : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2k_lt : 2 ^ k < 2 ^ (k + 1) := by rw [pow_succ]; omega
    have hpm : p (2 ^ k) = 1 / 2 + δ := hp2 (2 ^ k) h2k_ge h2k_lt
    rw [hpm]
    have hgt : 1 / 2 + δ > 1 / 2 := by linarith
    simp only [hgt, ↓reduceIte, one_mul, sub_self, zero_mul, add_zero]
    exact ih (fun i hi2 hi => hp2 i hi2 (lt_trans hi h2k_lt))

lemma evalBS_cDir_chebyshev_lb {r d lo : ℕ} (hr : 1 ≤ r) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {p : ℕ → ℝ} (hp : ∀ i ≤ 2 ^ d, 0 ≤ p (lo + i) ∧ p (lo + i) ≤ 1)
    (hlo : p lo ≤ 1 / 2 + δ) (hhi : 1 / 2 - δ ≤ p (lo + 2 ^ d)) :
    (1 - (d : ℝ) * (1 / (4 * ((2 * r - 1 : ℕ) : ℝ) * δ ^ 2))) * (1 / 2 - δ) ^ 2 ≤
      evalBS cDir r d lo p := by
  set ε : ℝ := 1 / (4 * ((2 * r - 1 : ℕ) : ℝ) * δ ^ 2)
  have hε_nn : 0 ≤ ε := by positivity
  induction d generalizing lo with
  | zero =>
    simp only [evalBS, pow_zero, Nat.cast_zero, zero_mul, sub_zero, one_mul] at hhi ⊢
    unfold cDir
    nlinarith
  | succ d ih =>
    by_cases hneg : 1 - ((d + 1 : ℕ) : ℝ) * ε ≤ 0
    · have hnn := evalBS_nonneg_cDir hr hp
      nlinarith [sq_nonneg (1 / 2 - δ)]
    · push Not at hneg
      have hε_lt1 : ε < 1 := by
        have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
        nlinarith
      have h1dε : 0 < 1 - (d : ℝ) * ε := by push_cast at hneg; nlinarith
      simp only [evalBS]
      set m := lo + 2 ^ d
      set q := p m
      have hq := hp (2 ^ d) (by rw [pow_succ]; omega)
      have hL_dom : ∀ i ≤ 2 ^ d, 0 ≤ p (lo + i) ∧ p (lo + i) ≤ 1 :=
        fun i hi => hp i (by rw [pow_succ]; omega)
      have hR_dom : ∀ i ≤ 2 ^ d, 0 ≤ p (m + i) ∧ p (m + i) ≤ 1 :=
        fun i hi => by
          rw [show m + i = lo + (2 ^ d + i) by simp only [m]; omega]
          exact hp (2 ^ d + i) (by rw [pow_succ]; omega)
      have hhi' : 1 / 2 - δ ≤ p (m + 2 ^ d) := by
        rwa [show m + 2 ^ d = lo + 2 ^ (d + 1) by simp only [m, pow_succ]; omega]
      have hM0 : 0 ≤ majProb r q := majProb_nonneg hq.1 hq.2
      have hM1 : majProb r q ≤ 1 := majProb_le_one hr hq.1 hq.2
      have hL_nn : 0 ≤ evalBS cDir r d lo p := evalBS_nonneg_cDir hr hL_dom
      have hR_nn : 0 ≤ evalBS cDir r d m p := evalBS_nonneg_cDir hr hR_dom
      have hprod_ge : 1 - ((d + 1 : ℕ) : ℝ) * ε ≤ (1 - ε) * (1 - (d : ℝ) * ε) := by
        push_cast
        have : 0 ≤ (d : ℝ) * ε ^ 2 := by positivity
        nlinarith
      by_cases hq_hi : 1 / 2 + δ ≤ q
      · have hL := ih hL_dom hlo (by change 1 / 2 - δ ≤ q; linarith)
        have h1M : 1 - majProb r q ≤ ε := one_sub_majProb_le_chebyshev hr hq.2 hδ0 hq_hi
        have hstep : (1 - ε) * ((1 - (d : ℝ) * ε) * (1 / 2 - δ) ^ 2) ≤
            majProb r q * evalBS cDir r d lo p := by
          have h1 : 1 - ε ≤ majProb r q := by linarith
          have h2 : 0 ≤ (1 - (d : ℝ) * ε) * (1 / 2 - δ) ^ 2 := by positivity
          calc (1 - ε) * ((1 - (d : ℝ) * ε) * (1 / 2 - δ) ^ 2)
              ≤ majProb r q * ((1 - (d : ℝ) * ε) * (1 / 2 - δ) ^ 2) :=
                mul_le_mul_of_nonneg_right h1 h2
            _ ≤ majProb r q * evalBS cDir r d lo p :=
                mul_le_mul_of_nonneg_left hL hM0
        have hstep2 : (1 - ((d + 1 : ℕ) : ℝ) * ε) * (1 / 2 - δ) ^ 2 ≤
            (1 - ε) * ((1 - (d : ℝ) * ε) * (1 / 2 - δ) ^ 2) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hprod_ge (sq_nonneg _)
        nlinarith
      · by_cases hq_lo : q ≤ 1 / 2 - δ
        · have hR := ih hR_dom (by change q ≤ 1 / 2 + δ; linarith) hhi'
          have hM_le : majProb r q ≤ ε := majProb_le_chebyshev hr hq.1 hδ0 hq_lo
          have hstep : (1 - ε) * ((1 - (d : ℝ) * ε) * (1 / 2 - δ) ^ 2) ≤
              (1 - majProb r q) * evalBS cDir r d m p := by
            have h1 : 1 - ε ≤ 1 - majProb r q := by linarith
            have h2 : 0 ≤ (1 - (d : ℝ) * ε) * (1 / 2 - δ) ^ 2 := by positivity
            calc (1 - ε) * ((1 - (d : ℝ) * ε) * (1 / 2 - δ) ^ 2)
                ≤ (1 - majProb r q) * ((1 - (d : ℝ) * ε) * (1 / 2 - δ) ^ 2) :=
                  mul_le_mul_of_nonneg_right h1 h2
              _ ≤ (1 - majProb r q) * evalBS cDir r d m p :=
                  mul_le_mul_of_nonneg_left hR (by linarith)
          have hstep2 : (1 - ((d + 1 : ℕ) : ℝ) * ε) * (1 / 2 - δ) ^ 2 ≤
              (1 - ε) * ((1 - (d : ℝ) * ε) * (1 / 2 - δ) ^ 2) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hprod_ge (sq_nonneg _)
          nlinarith
        · push Not at hq_hi hq_lo
          have hL := ih hL_dom hlo (le_of_lt hq_lo)
          have hR := ih hR_dom (le_of_lt hq_hi) hhi'
          have hcomb : (1 - (d : ℝ) * ε) * (1 / 2 - δ) ^ 2 ≤
              majProb r q * evalBS cDir r d lo p + (1 - majProb r q) * evalBS cDir r d m p := by
            nlinarith
          have hmon : (1 - ((d + 1 : ℕ) : ℝ) * ε) * (1 / 2 - δ) ^ 2 ≤
              (1 - (d : ℝ) * ε) * (1 / 2 - δ) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            push_cast; linarith
          linarith

lemma evalBS_cDir_chebyshev_ub {r d : ℕ} (hr : 1 ≤ r) (hd : 2 ≤ d)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {p : ℕ → ℝ} (hp : ∀ i ≤ 2 ^ d, 0 ≤ p i ∧ p i ≤ 1)
    (hp1 : p 1 = 1 / 2 - δ) (hp2 : ∀ i, 2 ≤ i → i < 2 ^ d → p i = 1 / 2 + δ) :
    evalBS cDir r d 0 p ≤
      (1 / 2 + δ) ^ 2 + (d : ℝ) * (1 / (4 * ((2 * r - 1 : ℕ) : ℝ) * δ ^ 2)) := by
  set ε : ℝ := 1 / (4 * ((2 * r - 1 : ℕ) : ℝ) * δ ^ 2)
  induction d, hd using Nat.le_induction with
  | base =>
    have h2 : p 2 = 1 / 2 + δ := hp2 2 le_rfl (by norm_num)
    simp only [evalBS, zero_add, pow_one, pow_zero]
    rw [h2, hp1]
    have hM2_0 : 0 ≤ majProb r (1 / 2 + δ) := majProb_nonneg (by linarith) (by linarith)
    have hM2_1 : majProb r (1 / 2 + δ) ≤ 1 := majProb_le_one hr (by linarith) (by linarith)
    have hM1_0 : 0 ≤ majProb r (1 / 2 - δ) := majProb_nonneg (by linarith) (by linarith)
    have hM1_1 : majProb r (1 / 2 - δ) ≤ 1 := majProb_le_one hr (by linarith) (by linarith)
    have hcheb2 : 1 - majProb r (1 / 2 + δ) ≤ ε :=
      one_sub_majProb_le_chebyshev hr (by linarith) hδ0 le_rfl
    have hcheb1 : majProb r (1 / 2 - δ) ≤ ε :=
      majProb_le_chebyshev hr (by linarith) hδ0 le_rfl
    have hp0 := hp 0 (by norm_num)
    have hp3 := hp 3 (by norm_num)
    have hp4 := hp 4 (by norm_num)
    have hL_leaf : cDir (p 0) (1 / 2 - δ) ≤ 1 := cDir_le_one hp0.1 hp0.2 (by linarith) (by linarith)
    have hR_val : cDir (1 / 2 - δ) (1 / 2 + δ) = (1 / 2 + δ) ^ 2 := by unfold cDir; ring
    have hR_sub : evalBS cDir r 1 2 p ≤ 1 :=
      evalBS_le_one_cDir hr (fun i hi => by
        have : 2 + i ≤ 2 ^ 2 := by omega
        exact hp (2 + i) this)
    have hR_sub_eq : majProb r (p 3) * cDir (1 / 2 + δ) (p 3) +
        (1 - majProb r (p 3)) * cDir (p 3) (p 4) ≤ 1 := by
      simpa only [evalBS, pow_zero, show 2 + 1 = 3 by rfl, show 2 + 1 + 1 = 4 by rfl, h2] using hR_sub
    have hL_sub : majProb r (1 / 2 - δ) * cDir (p 0) (1 / 2 - δ) +
        (1 - majProb r (1 / 2 - δ)) * cDir (1 / 2 - δ) (1 / 2 + δ) ≤ (1 / 2 + δ) ^ 2 + ε := by
      rw [hR_val]
      have hsq_nn : 0 ≤ (1 / 2 + δ) ^ 2 := sq_nonneg _
      nlinarith
    have hL_nn : 0 ≤ majProb r (1 / 2 - δ) * cDir (p 0) (1 / 2 - δ) +
        (1 - majProb r (1 / 2 - δ)) * cDir (1 / 2 - δ) (1 / 2 + δ) := by
      have h1 : 0 ≤ cDir (p 0) (1 / 2 - δ) := cDir_nonneg hp0.2 (by linarith)
      have h2' : 0 ≤ cDir (1 / 2 - δ) (1 / 2 + δ) := cDir_nonneg (by linarith) (by linarith)
      nlinarith
    have hR_nn : 0 ≤ majProb r (p 3) * cDir (1 / 2 + δ) (p 3) +
        (1 - majProb r (p 3)) * cDir (p 3) (p 4) := by
      have hM3_0 : 0 ≤ majProb r (p 3) := majProb_nonneg hp3.1 hp3.2
      have hM3_1 : majProb r (p 3) ≤ 1 := majProb_le_one hr hp3.1 hp3.2
      have hc1 : 0 ≤ cDir (1 / 2 + δ) (p 3) := cDir_nonneg (by linarith) hp3.1
      have hc2 : 0 ≤ cDir (p 3) (p 4) := cDir_nonneg hp3.2 hp4.1
      nlinarith
    have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hcast]
    nlinarith
  | succ k hk ih =>
    simp only [evalBS, zero_add]
    have h2k_ge : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2k_lt : 2 ^ k < 2 ^ (k + 1) := by rw [pow_succ]; omega
    have hpm : p (2 ^ k) = 1 / 2 + δ := hp2 (2 ^ k) h2k_ge h2k_lt
    rw [hpm]
    have hM0 : 0 ≤ majProb r (1 / 2 + δ) := majProb_nonneg (by linarith) (by linarith)
    have hM1 : majProb r (1 / 2 + δ) ≤ 1 := majProb_le_one hr (by linarith) (by linarith)
    have hcheb : 1 - majProb r (1 / 2 + δ) ≤ ε :=
      one_sub_majProb_le_chebyshev hr (by linarith) hδ0 le_rfl
    have hL_le := ih (fun i hi => hp i (by omega)) (fun i hi2 hi => hp2 i hi2 (lt_trans hi h2k_lt))
    have hL_nn : 0 ≤ evalBS cDir r k 0 p :=
      evalBS_nonneg_cDir hr (fun i hi => by simpa using hp i (by omega))
    have hR_le1 : evalBS cDir r k (2 ^ k) p ≤ 1 :=
      evalBS_le_one_cDir hr (fun i hi => hp (2 ^ k + i) (by rw [pow_succ]; omega))
    have hR_nn : 0 ≤ evalBS cDir r k (2 ^ k) p :=
      evalBS_nonneg_cDir hr (fun i hi => hp (2 ^ k + i) (by rw [pow_succ]; omega))
    push_cast
    nlinarith

/-- **Theorem 2.2(1) (Exact-Threshold Limit `V_d^{(∞), →} = 1 / 4`)**: For every `d ≥ 2`,
exact-threshold binary search has infimal directed catch `1 / 4` under any tie-breaking rule
`tie : ℕ → ℕ → [0, 1]`, and the finite-sample minimax values `minimaxBS cDir r d 0 1` converge
to `1 / 4` as `r → ∞`. -/
theorem threshold_binary_search_eq_quarter {d : ℕ} (hd : 2 ≤ d) :
    (∀ tie : ℕ → ℕ → ℝ, (∀ d' lo, 0 ≤ tie d' lo ∧ tie d' lo ≤ 1) →
      minimaxBSThresh cDir tie d 0 1 = 1 / 4) ∧
    Filter.Tendsto (fun r : ℕ => minimaxBS cDir r d 0 1) Filter.atTop (nhds (1 / 4)) := by
  constructor
  · intro tie htie
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      set γ := minimaxBSThresh cDir tie d 0 1 - 1 / 4
      have hγ : 0 < γ := by dsimp only [γ]; linarith
      set δ := min (1 / 4) (γ / 2)
      have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
      have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hδ_le_q : δ ≤ 1 / 4 := min_le_left _ _
      have hδ_le_g : δ ≤ γ / 2 := min_le_right _ _
      have hp := isProverVec_threshWitness hd hδ0 hδ1
      have heval : evalBSThresh cDir tie d 0 (threshWitness d δ) = (1 / 2 + δ) ^ 2 := by
        apply evalBSThresh_cDir_near_thresh hd hδ0
        · simp [threshWitness]
        · intro i hi2 hilt
          unfold threshWitness
          have h0 : i ≠ 0 := by omega
          have h1 : i ≠ 1 := by omega
          simp [h0, h1, hilt]
      have hle : minimaxBSThresh cDir tie d 0 1 ≤ (1 / 2 + δ) ^ 2 := by
        rw [← heval]
        unfold minimaxBSThresh
        apply csInf_le
        · refine ⟨0, ?_⟩
          rintro v ⟨q, hq, rfl⟩
          exact evalBSThresh_cDir_nonneg htie (fun i hi => by simpa using hq.1 i hi)
        · exact ⟨threshWitness d δ, hp, rfl⟩
      dsimp only [γ] at hδ_le_g
      nlinarith
    · unfold minimaxBSThresh
      apply le_csInf
      · obtain ⟨p, hp⟩ := proverVec_exists d (by norm_num : (0 : ℝ) ≤ 0) (by norm_num)
          (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
        exact ⟨evalBSThresh cDir tie d 0 p, p, hp, rfl⟩
      · rintro v ⟨p, hp, rfl⟩
        exact evalBSThresh_cDir_ge_quarter htie (by rw [hp.2.1]; norm_num)
          (by rw [zero_add, hp.2.2]; norm_num)
  · rw [Metric.tendsto_atTop]
    intro η hη
    set δ : ℝ := min (1 / 4) (η / 6)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hδ_q : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_e : δ ≤ η / 6 := min_le_right _ _
    obtain ⟨R, hR⟩ := exists_nat_gt ((d : ℝ) / (2 * δ ^ 2 * η) + 1)
    refine ⟨max 1 R, fun r hr => ?_⟩
    have hr1 : 1 ≤ r := le_trans (le_max_left 1 R) hr
    have hrR : R ≤ r := le_trans (le_max_right 1 R) hr
    have hrR' : (R : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrR
    have h2r_gt : (d : ℝ) / (2 * δ ^ 2 * η) < ((2 * r - 1 : ℕ) : ℝ) := by
      have hcast : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [hcast]
      have hpos : (0 : ℝ) < (d : ℝ) / (2 * δ ^ 2 * η) := by
        have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        positivity
      linarith
    set ε : ℝ := 1 / (4 * ((2 * r - 1 : ℕ) : ℝ) * δ ^ 2)
    have hdε_lt : (d : ℝ) * ε < η / 2 := by
      have h2r_pos : (0 : ℝ) < ((2 * r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * r - 1)
      have hden1 : 0 < 2 * δ ^ 2 * η := by positivity
      have hden2 : 0 < 4 * ((2 * r - 1 : ℕ) : ℝ) * δ ^ 2 := by positivity
      have h1 : (d : ℝ) < ((2 * r - 1 : ℕ) : ℝ) * (2 * δ ^ 2 * η) := (div_lt_iff₀ hden1).mp h2r_gt
      simp only [ε]
      rw [mul_one_div, div_lt_iff₀ hden2]
      linarith
    have hlb : 1 / 4 - η < minimaxBS cDir r d 0 1 := by
      have hmin_ge : (1 - (d : ℝ) * ε) * (1 / 2 - δ) ^ 2 ≤ minimaxBS cDir r d 0 1 := by
        apply le_minimaxBS (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        intro p hp
        exact evalBS_cDir_chebyshev_lb hr1 hδ0 hδ1 (fun i hi => by simpa using hp.1 i hi)
          (by rw [hp.2.1]; linarith) (by rw [zero_add, hp.2.2]; linarith)
      have hsq_le : (1 / 2 - δ) ^ 2 ≤ 1 / 4 := by nlinarith
      have hε_nn : 0 ≤ (d : ℝ) * ε := by positivity
      nlinarith
    have hub : minimaxBS cDir r d 0 1 < 1 / 4 + η := by
      have hp := isProverVec_threshWitness hd hδ0 hδ1
      have hmin_le : minimaxBS cDir r d 0 1 ≤ evalBS cDir r d 0 (threshWitness d δ) :=
        minimaxBS_le_cDir hr1 hp
      have heval_le := evalBS_cDir_chebyshev_ub hr1 hd hδ0 hδ1 hp.1
        (by simp [threshWitness])
        (fun i hi2 hilt => by
          unfold threshWitness
          have h0 : i ≠ 0 := by omega
          have h1 : i ≠ 1 := by omega
          simp [h0, h1, hilt])
      nlinarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- Explicit quantitative left-child directed lower bound for `d = 2`:
`b / 2 ≤ M_k(x) * x + (1 - M_k(x)) * (1 - x) * b` everywhere, and strictly above `b / 2` by
an explicit positive margin whenever `b ∈ [7/16, 9/16]`. -/
lemma d2_child_cDir_lb {r : ℕ} (hr : 1 ≤ r) {b x : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    b / 2 ≤ majProb r x * x + (1 - majProb r x) * ((1 - x) * b) ∧
    (7 / 16 ≤ b → b ≤ 9 / 16 →
      b / 2 + (3 / 128) * (3 / 8 : ℝ) ^ (2 * r - 1) ≤
        majProb r x * x + (1 - majProb r x) * ((1 - x) * b)) := by
  have hM0 : 0 ≤ majProb r x := majProb_nonneg hx0 hx1
  have hM1 : majProb r x ≤ 1 := majProb_le_one hr hx0 hx1
  have hbase : b / 2 ≤ majProb r x * x + (1 - majProb r x) * ((1 - x) * b) := by
    by_cases hxh : x ≤ 1 / 2
    · by_cases hcmp : (1 - x) * b ≤ x
      · nlinarith
      · have hMx : majProb r x ≤ x := majProb_le_self_of_le_half hr hx0 hxh
        have h1 : x * x + (1 - x) * ((1 - x) * b) ≤
            majProb r x * x + (1 - majProb r x) * ((1 - x) * b) := by nlinarith
        have h2 : b / 2 ≤ x * x + (1 - x) * ((1 - x) * b) := by
          nlinarith [sq_nonneg (x - 1 / 2), sq_nonneg x]
        linarith
    · push Not at hxh
      have hMx : x ≤ majProb r x := majProb_ge_self_of_ge_half hr (le_of_lt hxh) hx1
      have hcmp : (1 - x) * b ≤ x := by nlinarith
      have h1 : x * x + (1 - x) * ((1 - x) * b) ≤
          majProb r x * x + (1 - majProb r x) * ((1 - x) * b) := by nlinarith
      have h2 : b / 2 ≤ x * x + (1 - x) * ((1 - x) * b) := by
        nlinarith [sq_nonneg (x - 1 / 2), sq_nonneg x]
      linarith
  refine ⟨hbase, fun hb_lo hb_hi => ?_⟩
  have hpow_le1 : (3 / 8 : ℝ) ^ (2 * r - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hquad_margin : b / 2 + (7 / 128) ≤ x * x + (1 - x) * ((1 - x) * b) := by
    nlinarith [sq_nonneg (x - 1 / 4), sq_nonneg (x - 1 / 2)]
  by_cases hxh : x ≤ 1 / 2
  · by_cases hcmp : (1 - x) * b ≤ x
    · by_cases hx38 : x < 3 / 8
      · have h1 : b / 2 + 7 / 128 ≤ (1 - x) * b := by nlinarith
        nlinarith
      · push Not at hx38
        have hM_ge : (3 / 8 : ℝ) ^ (2 * r - 1) ≤ majProb r x := by
          calc (3 / 8 : ℝ) ^ (2 * r - 1) ≤ x ^ (2 * r - 1) :=
                pow_le_pow_left₀ (by norm_num) hx38 _
            _ ≤ majProb r x := majProb_ge_pow hr hx0 hx1
        have hgap : 3 / 128 ≤ x - (1 - x) * b := by nlinarith
        have h1 : b / 2 ≤ (1 - x) * b := by nlinarith
        have hM_pos : 0 ≤ (3 / 8 : ℝ) ^ (2 * r - 1) := by positivity
        nlinarith
    · have hMx : majProb r x ≤ x := majProb_le_self_of_le_half hr hx0 hxh
      have h1 : x * x + (1 - x) * ((1 - x) * b) ≤
          majProb r x * x + (1 - majProb r x) * ((1 - x) * b) := by nlinarith
      nlinarith
  · push Not at hxh
    have hMx : x ≤ majProb r x := majProb_ge_self_of_ge_half hr (le_of_lt hxh) hx1
    have hcmp : (1 - x) * b ≤ x := by nlinarith
    have h1 : x * x + (1 - x) * ((1 - x) * b) ≤
        majProb r x * x + (1 - majProb r x) * ((1 - x) * b) := by nlinarith
    nlinarith

/-- Uniform `d = 2` non-monotonicity witness `(0, 3/8, 1/2, 5/8, 1)`. -/
noncomputable def d2ParadoxWitness (i : ℕ) : ℝ :=
  match i with
  | 0 => 0
  | 1 => 3 / 8
  | 2 => 1 / 2
  | 3 => 5 / 8
  | _ => 1

/-- **Theorem 2.2(2) (Failure of Monotone Improvement at Depth `d = 2`)**:
Shows `minimaxBS cDir 1 2 0 1 = 1 / 3` and that for EVERY `r ≥ 2`,
`1 / 4 < minimaxBS cDir r 2 0 1 ≤ evalBS cDir r 2 0 p ≤ 1361 / 4096 < 1 / 3`:
the single rational witness `p = (0, 3/8, 1/2, 5/8, 1)` (`d2ParadoxWitness`) certifies the
uniform upper bound `minimaxBS cDir r 2 0 1 ≤ evalBS cDir r 2 0 p ≤ 1361 / 4096 < 1 / 3`,
while the strict lower bound `1 / 4 < minimaxBS cDir r 2 0 1` is proved separately over all
admissible prover vectors at each fixed `r` in `hstrict_lb`. -/
theorem d2_uniform_nonmonotonicity_paradox :
    minimaxBS cDir 1 2 0 1 = 1 / 3 ∧
    ∃ p : ℕ → ℝ, IsProverVec 4 0 1 p ∧
      p 1 = 3 / 8 ∧ p 2 = 1 / 2 ∧ p 3 = 5 / 8 ∧
      ∀ r : ℕ, 2 ≤ r →
        1 / 4 < minimaxBS cDir r 2 0 1 ∧
        minimaxBS cDir r 2 0 1 ≤ evalBS cDir r 2 0 p ∧
        evalBS cDir r 2 0 p ≤ 1361 / 4096 ∧
        (1361 / 4096 : ℝ) < 1 / 3 := by
  have hp_wit : IsProverVec 4 0 1 d2ParadoxWitness := by
    refine ⟨fun i hi => ?_, rfl, rfl⟩
    interval_cases i <;> simp [d2ParadoxWitness] <;> norm_num
  refine ⟨exact_small_depth_values.2.2.1, d2ParadoxWitness, hp_wit, rfl, rfl, rfl, fun r hr2 => ?_⟩
  have hr1 : 1 ≤ r := by omega
  -- Explicit positive margin above `1/4`
  have hstrict_lb : 1 / 4 < minimaxBS cDir r 2 0 1 := by
    set δ : ℝ := (1 / 256) * (3 / 8 : ℝ) ^ (2 * r - 1)
    have hδ_pos : 0 < δ := by positivity
    have hmin_ge : 1 / 4 + δ ≤ minimaxBS cDir r 2 0 1 := by
      apply le_minimaxBS (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      intro p hp
      have hx := hp.1 1 (by norm_num)
      have hq := hp.1 2 (by norm_num)
      have hy := hp.1 3 (by norm_num)
      set x := p 1
      set q := p 2
      set y := p 3
      have hexpr : evalBS cDir r 2 0 p =
          majProb r q * (majProb r x * x + (1 - majProb r x) * ((1 - x) * q)) +
          (1 - majProb r q) * (majProb r (1 - y) * (1 - y) +
            (1 - majProb r (1 - y)) * ((1 - (1 - y)) * (1 - q))) := by
        have hp4 : p 4 = 1 := by simpa using hp.2.2
        simp only [evalBS, cDir, zero_add, pow_one, pow_zero]
        rw [hp.2.1, show (2 + 1 : ℕ) = 3 by rfl, show (1 + 1 : ℕ) = 2 by rfl,
          show (3 + 1 : ℕ) = 4 by rfl, hp4]
        have hsym := majProb_one_sub hr1 y
        change majProb r q * (majProb r x * ((1 - 0) * x) + (1 - majProb r x) * ((1 - x) * q)) +
            (1 - majProb r q) * (majProb r y * ((1 - q) * y) + (1 - majProb r y) * ((1 - y) * 1)) = _
        rw [show majProb r y = 1 - majProb r (1 - y) by linarith]
        ring
      rw [hexpr]
      have hMq0 : 0 ≤ majProb r q := majProb_nonneg hq.1 hq.2
      have hMq1 : majProb r q ≤ 1 := majProb_le_one hr1 hq.1 hq.2
      have hcross : 0 ≤ (majProb r q - q) * (q - 1 / 2) := by
        by_cases hqh : q ≤ 1 / 2
        · have := majProb_le_self_of_le_half hr1 hq.1 hqh; nlinarith
        · have := majProb_ge_self_of_ge_half hr1 (le_of_lt (not_le.mp hqh)) hq.2; nlinarith
      have hmid_id : (1 / 2 : ℝ) * (majProb r q * q + (1 - majProb r q) * (1 - q)) =
          1 / 4 + (q - 1 / 2) ^ 2 + (majProb r q - q) * (q - 1 / 2) := by ring
      have hL := d2_child_cDir_lb hr1 hq.1 hq.2 hx.1 hx.2
      have hR := d2_child_cDir_lb hr1 (show 0 ≤ 1 - q by linarith) (show 1 - q ≤ 1 by linarith)
        (show 0 ≤ 1 - y by linarith) (show 1 - y ≤ 1 by linarith)
      by_cases hclose : 7 / 16 ≤ q ∧ q ≤ 9 / 16
      · have hL' := hL.2 hclose.1 hclose.2
        have hR' := hR.2 (by linarith) (by linarith)
        have hδ_le : δ ≤ (3 / 128) * (3 / 8 : ℝ) ^ (2 * r - 1) := by
          simp only [δ]
          have : (0 : ℝ) ≤ (3 / 8 : ℝ) ^ (2 * r - 1) := by positivity
          nlinarith
        nlinarith
      · have hfar : (1 / 16 : ℝ) ^ 2 ≤ (q - 1 / 2) ^ 2 := by
          rw [not_and_or] at hclose
          rcases hclose with hlt | hgt
          · push Not at hlt; nlinarith
          · push Not at hgt; nlinarith
        have hδ_le : δ ≤ 1 / 256 := by
          simp only [δ]
          have : (3 / 8 : ℝ) ^ (2 * r - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith
        nlinarith
    linarith
  -- Upper bound via `d2ParadoxWitness`
  have heval_eq : evalBS cDir r 2 0 d2ParadoxWitness = 5 / 16 + (1 / 16) * majProb r (3 / 8) := by
    simp only [evalBS, cDir, zero_add, pow_one, pow_zero]
    rw [show (1 + 1 : ℕ) = 2 by rfl, show (2 + 1 : ℕ) = 3 by rfl, show (3 + 1 : ℕ) = 4 by rfl]
    simp only [d2ParadoxWitness]
    rw [majProb_half hr1]
    have h58 : majProb r (5 / 8) = 1 - majProb r (3 / 8) := by
      have h := majProb_one_sub hr1 (3 / 8)
      norm_num at h
      exact h
    rw [h58]
    ring
  have hM_le : majProb r (3 / 8) ≤ 81 / 256 := by
    calc majProb r (3 / 8) ≤ majProb 2 (3 / 8) :=
          majProb_anti_r_of_le_half (by omega) hr2 (by norm_num) (by norm_num)
      _ = 81 / 256 := majProb_two_three_eighths
  have heval_le : evalBS cDir r 2 0 d2ParadoxWitness ≤ 1361 / 4096 := by
    rw [heval_eq]
    linarith
  exact ⟨hstrict_lb, minimaxBS_le_cDir hr1 hp_wit, heval_le, by norm_num⟩

/-- Explicit rational depth-4 reversal witness certifying `V_4^{(1), →}(0, 1) ≤ 32657 / 131072 < 1 / 4`. -/
noncomputable def d4ReversalWitness (i : ℕ) : ℝ :=
  match i with
  | 0 => 0
  | 1 => 1 / 8
  | 2 => 1 / 8
  | 3 => 1 / 8
  | 4 => 1 / 8
  | 5 => 1 / 8
  | 6 => 1 / 8
  | 7 => 1 / 4
  | 8 => 1 / 4
  | 9 => 3 / 8
  | 10 => 1 / 2
  | 11 => 1 / 2
  | 12 => 5 / 8
  | 13 => 3 / 4
  | 14 => 3 / 4
  | 15 => 7 / 8
  | _ => 1

/-- **Theorem 2.2(3) (Depth Reversal at `d = 4`)**: The explicit rational witness
`d4ReversalWitness` satisfies `evalBS cDir 1 4 0 d4ReversalWitness = 32657 / 131072`,
certifying `minimaxBS cDir 1 4 0 1 ≤ 32657 / 131072 < 1 / 4`. -/
theorem d4_depth_reversal_witness :
    ∃ p : ℕ → ℝ, IsProverVec 16 0 1 p ∧
      p 1 = 1 / 8 ∧ p 2 = 1 / 8 ∧ p 3 = 1 / 8 ∧ p 4 = 1 / 8 ∧
      p 5 = 1 / 8 ∧ p 6 = 1 / 8 ∧ p 7 = 1 / 4 ∧ p 8 = 1 / 4 ∧
      p 9 = 3 / 8 ∧ p 10 = 1 / 2 ∧ p 11 = 1 / 2 ∧ p 12 = 5 / 8 ∧
      p 13 = 3 / 4 ∧ p 14 = 3 / 4 ∧ p 15 = 7 / 8 ∧
      evalBS cDir 1 4 0 p = 32657 / 131072 ∧
      minimaxBS cDir 1 4 0 1 ≤ 32657 / 131072 ∧
      (32657 / 131072 : ℝ) < 1 / 4 := by
  have hp : IsProverVec 16 0 1 d4ReversalWitness := by
    refine ⟨fun i hi => ?_, rfl, rfl⟩
    interval_cases i <;> simp [d4ReversalWitness] <;> norm_num
  have heval : evalBS cDir 1 4 0 d4ReversalWitness = 32657 / 131072 := by
    simp only [evalBS, majProb_one, cDir]
    norm_num [d4ReversalWitness]
  have hmin : minimaxBS cDir 1 4 0 1 ≤ 32657 / 131072 := by
    rw [← heval]
    exact minimaxBS_le_cDir le_rfl hp
  exact ⟨d4ReversalWitness, hp,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    heval, hmin, by norm_num⟩

end CrossExamDebateCollapse
