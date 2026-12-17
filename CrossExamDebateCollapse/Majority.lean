/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CrossExamDebateCollapse.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Odd-Sample Majority Probabilities (`CrossExamDebateCollapse.Majority`)

Pure-algebraic properties of the odd-sample majority probability `majProb r q = M_{2r-1}(q)`:
- Concrete evaluations at `r = 1, 2, 3` (`q = 3/8` and `q = 1/4`);
- Complement symmetry `majProb r (1 - q) = 1 - majProb r q`;
- Monotonicity in `q ∈ [0, 1]` (zero-calculus induction via Pascal's identity);
- Exact step-difference identity `majProb (r + 1) q - majProb r q = C_r * q^r * (1 - q)^r * (2q - 1)`;
- Theorem 2.1(1) algebraic tail bound `majProb r q ≤ C_r * q^r` and `1 - majProb r q ≤ C_r * (1 - q)^r`;
- Lower bounds `q^(2r-1) ≤ majProb r q` and `C_r * (1/2)^(r-1) * q^r ≤ majProb r q` on `[0, 1/2]`;
- Finite-sum variance identity and Chebyshev tail bound `majProb r q ≤ 1 / (4 * (2r-1) * δ^2)` for `r ≥ 1`, `δ > 0`, and `0 ≤ q ≤ 1/2 - δ`.
-/

@[expose] public section

namespace CrossExamDebateCollapse

/-- Binomial probability mass `P(n, q, j) = choose(n, j) * q^j * (1 - q)^(n - j)`. -/
def binomTerm (n : ℕ) (q : ℝ) (j : ℕ) : ℝ :=
  (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j)

/-- Binomial upper tail `∑_{j=k}^n choose(n, j) * q^j * (1 - q)^(n - j)`. -/
def binomTail (n k : ℕ) (q : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc k n, binomTerm n q j

/-- Expectation of `f : ℕ → ℝ` under `Binomial(n, q)` as a finite sum. -/
def binomExpect (n : ℕ) (q : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), binomTerm n q j * f j

lemma majProb_eq_binomTail (r : ℕ) (q : ℝ) :
    majProb r q = binomTail (2 * r - 1) r q := rfl

lemma binomTerm_nonneg {n j : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ binomTerm n q j := by
  unfold binomTerm
  positivity

lemma binomTerm_zero_of_gt {n j : ℕ} (h : n < j) (q : ℝ) :
    binomTerm n q j = 0 := by
  unfold binomTerm
  rw [Nat.choose_eq_zero_of_lt h]
  simp

lemma binomExpect_one (n : ℕ) (q : ℝ) :
    binomExpect n q (fun _ => 1) = 1 := by
  unfold binomExpect binomTerm
  simp only [mul_one]
  have h := add_pow q (1 - q) n
  rw [show q + (1 - q) = 1 by ring, one_pow] at h
  conv_rhs => rw [h]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma binomExpect_succ (n : ℕ) (q : ℝ) (f : ℕ → ℝ) :
    binomExpect (n + 1) q f =
      (1 - q) * binomExpect n q f + q * binomExpect n q (fun j => f (j + 1)) := by
  unfold binomExpect
  rw [Finset.sum_range_succ']
  have h0 : binomTerm (n + 1) q 0 * f 0 = (1 - q) * (binomTerm n q 0 * f 0) := by
    unfold binomTerm
    simp [pow_succ]
    ring
  have hstep : ∑ j ∈ Finset.range (n + 1), binomTerm (n + 1) q (j + 1) * f (j + 1) =
      (∑ j ∈ Finset.range (n + 1), (1 - q) * (binomTerm n q (j + 1) * f (j + 1))) +
      (∑ j ∈ Finset.range (n + 1), q * (binomTerm n q j * f (j + 1))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hlt : j < n
    · unfold binomTerm
      rw [Nat.choose_succ_succ, Nat.cast_add]
      have hsub1 : n + 1 - (j + 1) = n - j := by omega
      have hsub2 : n - j = (n - (j + 1)) + 1 := by omega
      rw [hsub1, pow_succ q j]
      conv_lhs => rw [hsub2, pow_succ (1 - q) (n - (j + 1))]
      conv_rhs => rw [hsub2, pow_succ (1 - q) (n - (j + 1))]
      ring
    · have hjeq : j = n := by omega
      rw [hjeq]
      unfold binomTerm
      rw [Nat.choose_self, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.choose_self]
      simp [pow_succ]
      ring
  rw [hstep, ← Finset.mul_sum, ← Finset.mul_sum]
  have hshift :
      (1 - q) * (∑ j ∈ Finset.range (n + 1), binomTerm n q (j + 1) * f (j + 1)) +
        (1 - q) * (binomTerm n q 0 * f 0) =
      (1 - q) * (∑ j ∈ Finset.range (n + 1), binomTerm n q j * f j) := by
    rw [← mul_add]
    congr 1
    have hsplit1 : ∑ j ∈ Finset.range (n + 1), binomTerm n q (j + 1) * f (j + 1) =
        ∑ j ∈ Finset.range n, binomTerm n q (j + 1) * f (j + 1) := by
      rw [Finset.sum_range_succ, binomTerm_zero_of_gt (Nat.lt_succ_self n), zero_mul, add_zero]
    rw [hsplit1, ← Finset.sum_range_succ' (fun j => binomTerm n q j * f j) n]
  linarith [h0, hshift]

lemma binomExpect_add (n : ℕ) (q : ℝ) (f g : ℕ → ℝ) :
    binomExpect n q (fun j => f j + g j) = binomExpect n q f + binomExpect n q g := by
  unfold binomExpect
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma binomExpect_sub (n : ℕ) (q : ℝ) (f g : ℕ → ℝ) :
    binomExpect n q (fun j => f j - g j) = binomExpect n q f - binomExpect n q g := by
  unfold binomExpect
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma binomExpect_const_mul (n : ℕ) (q c : ℝ) (f : ℕ → ℝ) :
    binomExpect n q (fun j => c * f j) = c * binomExpect n q f := by
  unfold binomExpect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma binomExpect_const (n : ℕ) (q c : ℝ) :
    binomExpect n q (fun _ => c) = c := by
  have h := binomExpect_const_mul n q c (fun _ => 1)
  simp only [mul_one, binomExpect_one] at h
  exact h

lemma binomExpect_id (n : ℕ) (q : ℝ) :
    binomExpect n q (fun j => (j : ℝ)) = (n : ℝ) * q := by
  induction n with
  | zero =>
    unfold binomExpect
    simp
  | succ n ih =>
    rw [binomExpect_succ]
    have h1 : binomExpect n q (fun j => ((j + 1 : ℕ) : ℝ)) = (n : ℝ) * q + 1 := by
      have heq : (fun j : ℕ => ((j + 1 : ℕ) : ℝ)) = (fun j : ℕ => (j : ℝ) + 1) := by
        ext j; push_cast; rfl
      rw [heq, binomExpect_add, ih, binomExpect_one]
    rw [ih, h1]
    push_cast
    ring

lemma binomExpect_sq (n : ℕ) (q : ℝ) :
    binomExpect n q (fun j => (j : ℝ) ^ 2) =
      (n : ℝ) * q * (1 - q) + ((n : ℝ) * q) ^ 2 := by
  induction n with
  | zero =>
    unfold binomExpect
    simp
  | succ n ih =>
    rw [binomExpect_succ]
    have h1 : binomExpect n q (fun j => ((j + 1 : ℕ) : ℝ) ^ 2) =
        binomExpect n q (fun j => (j : ℝ) ^ 2) +
          2 * binomExpect n q (fun j => (j : ℝ)) + 1 := by
      have heq : (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ 2) =
          (fun j : ℕ => ((j : ℝ) ^ 2 + 2 * (j : ℝ)) + 1) := by
        ext j; push_cast; ring
      rw [heq, binomExpect_add, binomExpect_add, binomExpect_const_mul, binomExpect_one]
    rw [h1, ih, binomExpect_id]
    push_cast
    ring

lemma binomExpect_variance (n : ℕ) (q : ℝ) :
    binomExpect n q (fun j => ((j : ℝ) - (n : ℝ) * q) ^ 2) = (n : ℝ) * q * (1 - q) := by
  have heq : (fun j : ℕ => ((j : ℝ) - (n : ℝ) * q) ^ 2) =
      (fun j : ℕ => ((j : ℝ) ^ 2 - (2 * (n : ℝ) * q) * (j : ℝ)) + ((n : ℝ) * q) ^ 2) := by
    ext j; ring
  rw [heq, binomExpect_add, binomExpect_sub, binomExpect_const_mul,
    binomExpect_sq, binomExpect_id, binomExpect_const]
  ring

lemma binomTail_eq_binomExpect_ite (n k : ℕ) (q : ℝ) :
    binomTail n k q = binomExpect n q (fun j => if k ≤ j then 1 else 0) := by
  unfold binomTail binomExpect
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
  omega

lemma binomTail_zero (n : ℕ) (q : ℝ) :
    binomTail n 0 q = 1 := by
  rw [binomTail_eq_binomExpect_ite]
  simpa using binomExpect_one n q

lemma binomTail_gt (n k : ℕ) (h : n < k) (q : ℝ) :
    binomTail n k q = 0 := by
  unfold binomTail
  have hempty : Finset.Icc k n = ∅ := Finset.Icc_eq_empty (by omega)
  rw [hempty, Finset.sum_empty]

lemma binomTail_succ_succ (n k : ℕ) (q : ℝ) :
    binomTail (n + 1) (k + 1) q =
      (1 - q) * binomTail n (k + 1) q + q * binomTail n k q := by
  rw [binomTail_eq_binomExpect_ite, binomExpect_succ,
    binomTail_eq_binomExpect_ite, binomTail_eq_binomExpect_ite]
  have hf : (fun j : ℕ => if k + 1 ≤ j + 1 then (1 : ℝ) else 0) =
      (fun j : ℕ => if k ≤ j then 1 else 0) := by
    ext j; simp
  rw [hf]

lemma binomTail_succ_same (n k : ℕ) (hk : 1 ≤ k) (q : ℝ) :
    binomTail (n + 1) k q =
      binomTail n k q + q * binomTerm n q (k - 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [binomTail_succ_succ]
  have hsplit : binomTail n k' q = binomTerm n q k' + binomTail n (k' + 1) q := by
    by_cases hkn : k' ≤ n
    · unfold binomTail
      rw [← Finset.insert_Icc_add_one_left_eq_Icc hkn, Finset.sum_insert]
      simp
    · rw [binomTail_gt n k' (by omega), binomTail_gt n (k' + 1) (by omega),
        binomTerm_zero_of_gt (by omega), add_zero]
  rw [hsplit, show k'.succ - 1 = k' by omega]
  ring

lemma binomTail_succ_step (n k : ℕ) (q : ℝ) :
    binomTail (n + 1) (k + 1) q =
      binomTail n k q - (1 - q) * binomTerm n q k := by
  rw [binomTail_succ_succ]
  have hsplit : binomTail n k q = binomTerm n q k + binomTail n (k + 1) q := by
    by_cases hkn : k ≤ n
    · unfold binomTail
      rw [← Finset.insert_Icc_add_one_left_eq_Icc hkn, Finset.sum_insert]
      simp
    · rw [binomTail_gt n k (by omega), binomTail_gt n (k + 1) (by omega),
        binomTerm_zero_of_gt (by omega), add_zero]
  rw [hsplit]
  ring

lemma binomTail_le_of_le {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    binomTail n k₂ q ≤ binomTail n k₁ q := by
  unfold binomTail
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro j _ _
    exact binomTerm_nonneg hq0 hq1

lemma binomTail_mono (n k : ℕ) {q₁ q₂ : ℝ}
    (hq1_0 : 0 ≤ q₁) (hq12 : q₁ ≤ q₂) (hq2_1 : q₂ ≤ 1) :
    binomTail n k q₁ ≤ binomTail n k q₂ := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [binomTail_zero]
    | succ k' => simp [binomTail_gt 0 (k' + 1) (by omega)]
  | succ n ih =>
    cases k with
    | zero => simp [binomTail_zero]
    | succ k' =>
      rw [binomTail_succ_succ, binomTail_succ_succ]
      have hq1_1 : q₁ ≤ 1 := le_trans hq12 hq2_1
      have hq2_0 : 0 ≤ q₂ := le_trans hq1_0 hq12
      have ha : binomTail n (k' + 1) q₁ ≤ binomTail n (k' + 1) q₂ := ih (k' + 1)
      have hb : binomTail n k' q₁ ≤ binomTail n k' q₂ := ih k'
      have hab : binomTail n (k' + 1) q₁ ≤ binomTail n k' q₁ :=
        binomTail_le_of_le (Nat.le_succ k') hq1_0 hq1_1
      nlinarith

lemma majProb_mono {r : ℕ} {q₁ q₂ : ℝ}
    (hq1_0 : 0 ≤ q₁) (hq12 : q₁ ≤ q₂) (hq2_1 : q₂ ≤ 1) :
    majProb r q₁ ≤ majProb r q₂ :=
  binomTail_mono (2 * r - 1) r hq1_0 hq12 hq2_1

lemma majProb_one (q : ℝ) : majProb 1 q = q := by
  unfold majProb
  simp

lemma majProb_two (q : ℝ) : majProb 2 q = 3 * q ^ 2 * (1 - q) + q ^ 3 := by
  unfold majProb
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  rw [show 2 * 2 - 1 = 3 by norm_num, hIcc, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  have hc2 : Nat.choose 3 2 = 3 := by decide
  have hc3 : Nat.choose 3 3 = 1 := by decide
  rw [hc2, hc3]
  norm_num

lemma majProb_three (q : ℝ) :
    majProb 3 q = 10 * q ^ 3 * (1 - q) ^ 2 + 5 * q ^ 4 * (1 - q) + q ^ 5 := by
  unfold majProb
  have hIcc : Finset.Icc 3 5 = {3, 4, 5} := by decide
  rw [show 2 * 3 - 1 = 5 by norm_num, hIcc]
  rw [Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
    Finset.sum_pair (by decide : (4 : ℕ) ≠ 5)]
  have hc3 : Nat.choose 5 3 = 10 := by decide
  have hc4 : Nat.choose 5 4 = 5 := by decide
  have hc5 : Nat.choose 5 5 = 1 := by decide
  rw [hc3, hc4, hc5]
  norm_num
  ring

lemma majProb_two_three_eighths : majProb 2 (3 / 8) = 81 / 256 := by
  rw [majProb_two]; norm_num

lemma majProb_three_quarter : majProb 3 (1 / 4) = 53 / 512 := by
  rw [majProb_three]; norm_num

lemma majProb_one_sub {r : ℕ} (hr : 1 ≤ r) (q : ℝ) :
    majProb r (1 - q) = 1 - majProb r q := by
  have htot : binomTail (2 * r - 1) 0 q = 1 := binomTail_zero (2 * r - 1) q
  have hdisj : Disjoint (Finset.range r) (Finset.Icc r (2 * r - 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_range, Finset.mem_Icc] at hj1 hj2
    omega
  have hunion : Finset.range r ∪ Finset.Icc r (2 * r - 1) = Finset.Icc 0 (2 * r - 1) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
    omega
  have hsplit :
      (∑ j ∈ Finset.range r, binomTerm (2 * r - 1) q j) + majProb r q = 1 := by
    rw [majProb_eq_binomTail, ← htot]
    unfold binomTail
    rw [← Finset.sum_union hdisj, hunion]
  have hbij :
      ∑ j ∈ Finset.range r, binomTerm (2 * r - 1) q j = majProb r (1 - q) := by
    rw [majProb_eq_binomTail]
    unfold binomTail
    refine Finset.sum_nbij (fun j => (2 * r - 1) - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      dsimp only at heq
      omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_image] at hk ⊢
      refine ⟨(2 * r - 1) - k, ?_, ?_⟩
      · simp only [Finset.mem_range]; omega
      · omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      unfold binomTerm
      have hjle : j ≤ 2 * r - 1 := by omega
      rw [Nat.choose_symm hjle]
      have hsub : 2 * r - 1 - (2 * r - 1 - j) = j := by omega
      rw [hsub, sub_sub_cancel]
      ring
  linarith

lemma majProb_nonneg {r : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ majProb r q := by
  rw [majProb_eq_binomTail]
  unfold binomTail
  exact Finset.sum_nonneg (fun _ _ => binomTerm_nonneg hq0 hq1)

lemma majProb_le_one {r : ℕ} (hr : 1 ≤ r) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    majProb r q ≤ 1 := by
  have hsym := majProb_one_sub hr q
  have hnn : 0 ≤ majProb r (1 - q) := majProb_nonneg (by linarith) (by linarith)
  linarith

lemma majProb_zero {r : ℕ} (hr : 1 ≤ r) : majProb r 0 = 0 := by
  unfold majProb
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_Icc] at hj
  have hjne : j ≠ 0 := by omega
  rw [zero_pow hjne]
  ring

lemma majProb_one_arg {r : ℕ} (hr : 1 ≤ r) : majProb r 1 = 1 := by
  have h := majProb_one_sub hr 0
  rw [sub_zero, majProb_zero hr, sub_zero] at h
  exact h

lemma majProb_half {r : ℕ} (hr : 1 ≤ r) : majProb r (1 / 2) = 1 / 2 := by
  have h := majProb_one_sub hr (1 / 2)
  norm_num at h
  linarith

lemma majProb_succ_sub {r : ℕ} (hr : 1 ≤ r) (q : ℝ) :
    majProb (r + 1) q - majProb r q =
      (Nat.choose (2 * r - 1) r : ℝ) * q ^ r * (1 - q) ^ r * (2 * q - 1) := by
  rw [majProb_eq_binomTail, majProb_eq_binomTail]
  have h1 : 2 * (r + 1) - 1 = (2 * r - 1) + 1 + 1 := by omega
  rw [h1, binomTail_succ_step, binomTail_succ_same (2 * r - 1) r hr]
  have hsub1 : (2 * r - 1) + 1 = 2 * r := by omega
  rw [hsub1]
  unfold binomTerm
  have hsym : (2 * r - 1).choose (r - 1) = (2 * r - 1).choose r := by
    have h := Nat.choose_symm (show r - 1 ≤ 2 * r - 1 by omega)
    rw [show 2 * r - 1 - (r - 1) = r by omega] at h
    exact h.symm
  have hmid : (2 * r).choose r = 2 * (2 * r - 1).choose r := by
    have h2r : 2 * r = (2 * r - 1) + 1 := by omega
    have hr1 : r = (r - 1) + 1 := by omega
    conv_lhs => rw [h2r, hr1, Nat.choose_succ_succ]
    rw [Nat.succ_eq_add_one, ← hr1, hsym]
    omega
  rw [hsym, hmid, Nat.cast_mul, Nat.cast_ofNat]
  have he1 : 2 * r - 1 - (r - 1) = r := by omega
  have he2 : 2 * r - r = r := by omega
  have hr1 : r = (r - 1) + 1 := by omega
  rw [he1, he2]
  have hqpow : q * q ^ (r - 1) = q ^ r := by
    conv_rhs => rw [hr1, pow_succ]
    ring
  calc binomTail (2 * r - 1) r q +
          q * (((2 * r - 1).choose r : ℝ) * q ^ (r - 1) * (1 - q) ^ r) -
        (1 - q) * (2 * ((2 * r - 1).choose r : ℝ) * q ^ r * (1 - q) ^ r) -
        binomTail (2 * r - 1) r q
      = ((2 * r - 1).choose r : ℝ) * (q * q ^ (r - 1)) * (1 - q) ^ r -
        (1 - q) * (2 * ((2 * r - 1).choose r : ℝ) * q ^ r * (1 - q) ^ r) := by ring
    _ = ((2 * r - 1).choose r : ℝ) * q ^ r * (1 - q) ^ r -
        (1 - q) * (2 * ((2 * r - 1).choose r : ℝ) * q ^ r * (1 - q) ^ r) := by rw [hqpow]
    _ = ((2 * r - 1).choose r : ℝ) * q ^ r * (1 - q) ^ r * (2 * q - 1) := by ring

lemma majProb_le_self_of_le_half {r : ℕ} (hr : 1 ≤ r) {q : ℝ}
    (hq0 : 0 ≤ q) (hqh : q ≤ 1 / 2) :
    majProb r q ≤ q := by
  induction r, hr using Nat.le_induction with
  | base => rw [majProb_one]
  | succ k hk ih =>
    have hdiff := majProb_succ_sub hk q
    have hnonpos : (Nat.choose (2 * k - 1) k : ℝ) * q ^ k * (1 - q) ^ k * (2 * q - 1) ≤ 0 := by
      have h1 : 0 ≤ (Nat.choose (2 * k - 1) k : ℝ) * q ^ k * (1 - q) ^ k := by
        have h1q : 0 ≤ 1 - q := by linarith
        positivity
      nlinarith
    linarith

lemma majProb_ge_self_of_ge_half {r : ℕ} (hr : 1 ≤ r) {q : ℝ}
    (hqh : 1 / 2 ≤ q) (hq1 : q ≤ 1) :
    q ≤ majProb r q := by
  have h := majProb_le_self_of_le_half hr (show 0 ≤ 1 - q by linarith) (show 1 - q ≤ 1 / 2 by linarith)
  rw [majProb_one_sub hr q] at h
  linarith

lemma majProb_anti_r_of_le_half {r₁ r₂ : ℕ} (hr1 : 1 ≤ r₁) (hr12 : r₁ ≤ r₂)
    {q : ℝ} (hq0 : 0 ≤ q) (hqh : q ≤ 1 / 2) :
    majProb r₂ q ≤ majProb r₁ q := by
  induction r₂, hr12 using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hdiff := majProb_succ_sub (le_trans hr1 hk) q
    have h1q : 0 ≤ 1 - q := by linarith
    have hnn : 0 ≤ (Nat.choose (2 * k - 1) k : ℝ) * q ^ k * (1 - q) ^ k := by positivity
    nlinarith

/-- **Theorem 2.1(1) (Algebraic Majority Tail Bound)**: For every `r ≥ 1` and `q ∈ [0, 1]`,
`majProb r q ≤ choose(2r - 1, r) * q^r` and `1 - majProb r q ≤ choose(2r - 1, r) * (1 - q)^r`. -/
theorem majProb_le_choose_mul_pow {r : ℕ} (hr : 1 ≤ r) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    majProb r q ≤ (Nat.choose (2 * r - 1) r : ℝ) * q ^ r ∧
      1 - majProb r q ≤ (Nat.choose (2 * r - 1) r : ℝ) * (1 - q) ^ r := by
  have hmain : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 →
      majProb r x ≤ (Nat.choose (2 * r - 1) r : ℝ) * x ^ r := by
    intro x hx0 hx1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have h2m : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    unfold majProb
    rw [h2m]
    have hshift :
        ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1),
          ((2 * m + 1).choose j : ℝ) * x ^ j * (1 - x) ^ (2 * m + 1 - j) =
        ∑ i ∈ Finset.range (m + 1),
          ((2 * m + 1).choose (m + 1 + i) : ℝ) * x ^ (m + 1 + i) * (1 - x) ^ (m - i) := by
      refine Finset.sum_nbij (fun j => j - (m + 1)) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
        dsimp only at heq
        omega
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_range, Set.mem_image] at hi ⊢
        refine ⟨m + 1 + i, ?_, by omega⟩
        simp only [Finset.mem_Icc]; omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        have he1 : m + 1 + (j - (m + 1)) = j := by omega
        have he2 : m - (j - (m + 1)) = 2 * m + 1 - j := by omega
        rw [he1, he2]
    rw [hshift]
    calc
      ∑ i ∈ Finset.range (m + 1),
          ((2 * m + 1).choose (m + 1 + i) : ℝ) * x ^ (m + 1 + i) * (1 - x) ^ (m - i)
        ≤ ∑ i ∈ Finset.range (m + 1),
            ((2 * m + 1).choose (m + 1) : ℝ) * x ^ (m + 1) *
              ((m.choose i : ℝ) * x ^ i * (1 - x) ^ (m - i)) := by
          apply Finset.sum_le_sum
          intro i hi
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hchoose_nat :
              (2 * m + 1).choose (m + 1 + i) ≤ (2 * m + 1).choose (m + 1) * m.choose i := by
            have hmul := Nat.choose_mul (n := 2 * m + 1) (k := m + 1 + i) (s := m + 1)
              (by omega)
            have hsub : 2 * m + 1 - (m + 1) = m := by omega
            have hsub2 : m + 1 + i - (m + 1) = i := by omega
            have hpos : 1 ≤ (m + 1 + i).choose (m + 1) := Nat.choose_pos (by omega)
            have hmul' : (2 * m + 1).choose (m + 1 + i) * (m + 1 + i).choose (m + 1) =
                (2 * m + 1).choose (m + 1) * m.choose i := by
              rw [hsub2, hsub] at hmul
              exact hmul
            calc (2 * m + 1).choose (m + 1 + i)
                = (2 * m + 1).choose (m + 1 + i) * 1 := (Nat.mul_one _).symm
              _ ≤ (2 * m + 1).choose (m + 1 + i) * (m + 1 + i).choose (m + 1) :=
                  Nat.mul_le_mul_left _ hpos
              _ = (2 * m + 1).choose (m + 1) * m.choose i := hmul'
          have hchoose :
              ((2 * m + 1).choose (m + 1 + i) : ℝ) ≤
                ((2 * m + 1).choose (m + 1) : ℝ) * (m.choose i : ℝ) := by
            exact_mod_cast hchoose_nat
          have h1x : 0 ≤ 1 - x := by linarith
          have hpow : 0 ≤ x ^ (m + 1 + i) * (1 - x) ^ (m - i) := by positivity
          calc ((2 * m + 1).choose (m + 1 + i) : ℝ) * x ^ (m + 1 + i) * (1 - x) ^ (m - i)
              = ((2 * m + 1).choose (m + 1 + i) : ℝ) * (x ^ (m + 1 + i) * (1 - x) ^ (m - i)) := by ring
            _ ≤ (((2 * m + 1).choose (m + 1) : ℝ) * (m.choose i : ℝ)) *
                  (x ^ (m + 1 + i) * (1 - x) ^ (m - i)) :=
                mul_le_mul_of_nonneg_right hchoose hpow
            _ = ((2 * m + 1).choose (m + 1) : ℝ) * x ^ (m + 1) *
                  ((m.choose i : ℝ) * x ^ i * (1 - x) ^ (m - i)) := by
                rw [pow_add]; ring
      _ = ((2 * m + 1).choose (m + 1) : ℝ) * x ^ (m + 1) *
            ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * x ^ i * (1 - x) ^ (m - i) := by
          rw [← Finset.mul_sum]
      _ = ((2 * m + 1).choose (m + 1) : ℝ) * x ^ (m + 1) := by
          have hb := binomExpect_one m x
          unfold binomExpect binomTerm at hb
          simp only [mul_one] at hb
          rw [hb, mul_one]
  refine ⟨hmain hq0 hq1, ?_⟩
  rw [← majProb_one_sub hr q]
  exact hmain (by linarith) (by linarith)

lemma majProb_ge_pow {r : ℕ} (hr : 1 ≤ r) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    q ^ (2 * r - 1) ≤ majProb r q := by
  rw [majProb_eq_binomTail]
  unfold binomTail
  have hmem : 2 * r - 1 ∈ Finset.Icc r (2 * r - 1) := by
    simp only [Finset.mem_Icc]; omega
  have hle := Finset.single_le_sum (f := fun j => binomTerm (2 * r - 1) q j)
    (fun _ _ => binomTerm_nonneg hq0 hq1) hmem
  unfold binomTerm at hle
  rw [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, mul_one] at hle
  exact hle

lemma majProb_ge_choose_mul_pow_mul_one_sub {r : ℕ} (hr : 1 ≤ r) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (Nat.choose (2 * r - 1) r : ℝ) * q ^ r * (1 - q) ^ (r - 1) ≤ majProb r q := by
  rw [majProb_eq_binomTail]
  unfold binomTail
  have hmem : r ∈ Finset.Icc r (2 * r - 1) := by
    simp only [Finset.mem_Icc]; omega
  have hle := Finset.single_le_sum (f := fun j => binomTerm (2 * r - 1) q j)
    (fun _ _ => binomTerm_nonneg hq0 hq1) hmem
  unfold binomTerm at hle
  rwa [show 2 * r - 1 - r = r - 1 by omega] at hle

lemma majProb_ge_cr_mul_pow {r : ℕ} (hr : 1 ≤ r) {q : ℝ}
    (hq0 : 0 ≤ q) (hqh : q ≤ 1 / 2) :
    (Nat.choose (2 * r - 1) r : ℝ) * (1 / 2 : ℝ) ^ (r - 1) * q ^ r ≤ majProb r q := by
  have hle := majProb_ge_choose_mul_pow_mul_one_sub hr hq0 (by linarith)
  have hpow : (1 / 2 : ℝ) ^ (r - 1) ≤ (1 - q) ^ (r - 1) :=
    pow_le_pow_left₀ (by norm_num) (by linarith) (r - 1)
  have hnn : 0 ≤ (Nat.choose (2 * r - 1) r : ℝ) * q ^ r := by positivity
  calc (Nat.choose (2 * r - 1) r : ℝ) * (1 / 2 : ℝ) ^ (r - 1) * q ^ r
      = ((Nat.choose (2 * r - 1) r : ℝ) * q ^ r) * (1 / 2 : ℝ) ^ (r - 1) := by ring
    _ ≤ ((Nat.choose (2 * r - 1) r : ℝ) * q ^ r) * (1 - q) ^ (r - 1) :=
        mul_le_mul_of_nonneg_left hpow hnn
    _ ≤ majProb r q := hle

lemma majProb_le_chebyshev {r : ℕ} (hr : 1 ≤ r) {q δ : ℝ}
    (hq0 : 0 ≤ q) (hδ : 0 < δ) (hq : q ≤ 1 / 2 - δ) :
    majProb r q ≤ 1 / (4 * ((2 * r - 1 : ℕ) : ℝ) * δ ^ 2) := by
  set n : ℕ := 2 * r - 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast (by omega : 0 < n)
  have hq1 : q ≤ 1 := by linarith
  have hvar := binomExpect_variance n q
  have hsub : ((n : ℝ) * δ) ^ 2 * majProb r q ≤
      binomExpect n q (fun j => ((j : ℝ) - (n : ℝ) * q) ^ 2) := by
    rw [majProb_eq_binomTail]
    unfold binomTail binomExpect
    rw [Finset.mul_sum]
    have hsubset : Finset.Icc r n ⊆ Finset.range (n + 1) := by
      intro j hj
      simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
      omega
    calc ∑ j ∈ Finset.Icc r n, ((n : ℝ) * δ) ^ 2 * binomTerm n q j
        ≤ ∑ j ∈ Finset.Icc r n, binomTerm n q j * ((j : ℝ) - (n : ℝ) * q) ^ 2 := by
          apply Finset.sum_le_sum
          intro j hj
          simp only [Finset.mem_Icc] at hj
          have hj_half : (n : ℝ) / 2 ≤ (j : ℝ) := by
            have : n ≤ 2 * j := by omega
            have hcast : (n : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast this
            linarith
          have hdiff : (n : ℝ) * δ ≤ (j : ℝ) - (n : ℝ) * q := by nlinarith
          have hsq : ((n : ℝ) * δ) ^ 2 ≤ ((j : ℝ) - (n : ℝ) * q) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hdiff 2
          have hbt := binomTerm_nonneg (n := n) (j := j) hq0 hq1
          nlinarith
      _ ≤ ∑ j ∈ Finset.range (n + 1), binomTerm n q j * ((j : ℝ) - (n : ℝ) * q) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
          intro j _ _
          exact mul_nonneg (binomTerm_nonneg hq0 hq1) (sq_nonneg _)
  have hqvar : (n : ℝ) * q * (1 - q) ≤ (n : ℝ) / 4 := by
    have : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
    nlinarith
  have hkey : ((n : ℝ) * δ) ^ 2 * majProb r q ≤ (n : ℝ) / 4 := by linarith
  have hden : 0 < 4 * (n : ℝ) * δ ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have hmul : majProb r q * (4 * (n : ℝ) * δ ^ 2) * (n : ℝ) ≤ (n : ℝ) := by
    nlinarith
  nlinarith

lemma one_sub_majProb_le_chebyshev {r : ℕ} (hr : 1 ≤ r) {q δ : ℝ}
    (hq1 : q ≤ 1) (hδ : 0 < δ) (hq : 1 / 2 + δ ≤ q) :
    1 - majProb r q ≤ 1 / (4 * ((2 * r - 1 : ℕ) : ℝ) * δ ^ 2) := by
  rw [← majProb_one_sub hr q]
  exact majProb_le_chebyshev hr (by linarith) hδ (by linarith)

end CrossExamDebateCollapse
