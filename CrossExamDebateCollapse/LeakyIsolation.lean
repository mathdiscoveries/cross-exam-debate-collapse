/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CrossExamDebateCollapse.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Leaky-Isolation Minimax and General-Alphabet Transition Invariance (`CrossExamDebateCollapse.LeakyIsolation`)

Proves Theorem 2.3:
- `leaky_isolation_lower_bound`: for every `N ≥ 1`, `M ≥ 1`, every finite-alphabet deterministic
  transition system `sys : TransitionSystem N`, and every `M`-state leaky-isolation strategy `D`,
  `∃ t : Fin N, max (1 / N) (1 / (2 * M)) ≤ leakyEdgeCatch D t`.
- `leaky_isolation_tightness`: whenever `sys` admits a false trajectory `y` (`y t ≠ trueState t`
  and `step t (y t) = y (t + 1)`), there exists `D : LeakyStrategy sys M` attaining
  `max_t leakyEdgeCatch D t = max (1 / N) (1 / (2 * M))` for ALL `N ≥ 1, M ≥ 1` (zero parity
  or divisibility exceptions), together with the judge-first contrast `sup_π inf_D ∑ π_t c_t = 1/N`.
-/

@[expose] public section

namespace CrossExamDebateCollapse

lemma pushforward_nonneg {α β : Type} [Fintype α] [DecidableEq β]
    (f : α → β) {μ : α → ℝ} (hμ : ∀ x, 0 ≤ μ x) (σ : β) :
    0 ≤ pushforward f μ σ := by
  unfold pushforward
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact hμ x
  · exact le_rfl

lemma pushforward_sum_eq_one {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) {μ : α → ℝ} (hμ : IsFiniteDist μ) :
    ∑ σ : β, pushforward f μ σ = 1 := by
  unfold pushforward
  rw [Finset.sum_comm]
  calc ∑ x : α, ∑ σ : β, (if f x = σ then μ x else 0)
      = ∑ x : α, μ x := by
        apply Finset.sum_congr rfl
        intro x _
        simp
    _ = 1 := hμ.2

lemma pushforward_isFiniteDist {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) {μ : α → ℝ} (hμ : IsFiniteDist μ) :
    IsFiniteDist (pushforward f μ) :=
  ⟨pushforward_nonneg f hμ.1, pushforward_sum_eq_one f hμ⟩

lemma pushforward_trueState_ge {N : ℕ} (sys : TransitionSystem N)
    (t : Fin N) {μ : sys.Alphabet t.castSucc → ℝ} (hμ : ∀ x, 0 ≤ μ x) :
    μ (sys.trueState t.castSucc) ≤
      pushforward (sys.step t) μ (sys.trueState t.succ) := by
  unfold pushforward
  have hle := Finset.single_le_sum
    (f := fun x : sys.Alphabet t.castSucc =>
      if sys.step t x = sys.trueState t.succ then μ x else 0)
    (fun x _ => by split_ifs; exact hμ x; exact le_rfl)
    (Finset.mem_univ (sys.trueState t.castSucc))
  simpa only [sys.step_trueState t, ↓reduceIte] using hle

/-- Indicator disagreement bound for two independent finite distributions on `α`:
`1 - ∑ σ, ν σ * μ σ ≥ ν s * (1 - μ s) + (1 - ν s) * μ s`, and `0 ≤ 1 - ∑ σ, ν σ * μ σ`. -/
lemma cond_catch_ge_indicator {α : Type} [Fintype α] [DecidableEq α]
    {ν μ : α → ℝ} (hν : IsFiniteDist ν) (hμ : IsFiniteDist μ) (s : α) :
    ν s * (1 - μ s) + (1 - ν s) * μ s ≤ 1 - ∑ σ : α, ν σ * μ σ ∧
      0 ≤ 1 - ∑ σ : α, ν σ * μ σ := by
  have hν_le1 : ν s ≤ 1 := by
    rw [← hν.2]
    exact Finset.single_le_sum (fun x _ => hν.1 x) (Finset.mem_univ s)
  have hμ_le1 : μ s ≤ 1 := by
    rw [← hμ.2]
    exact Finset.single_le_sum (fun x _ => hμ.1 x) (Finset.mem_univ s)
  set E : Finset α := Finset.univ.erase s
  have hsum_ν : ∑ σ ∈ E, ν σ = 1 - ν s := by
    have := Finset.add_sum_erase Finset.univ ν (Finset.mem_univ s)
    linarith [hν.2]
  have hsum_μ : ∑ σ ∈ E, μ σ = 1 - μ s := by
    have := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ s)
    linarith [hμ.2]
  have hdiag : ∑ σ ∈ E, ν σ * μ σ ≤ (∑ σ ∈ E, ν σ) * (∑ τ ∈ E, μ τ) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_le_sum
    intro σ hσ
    exact Finset.single_le_sum (f := fun τ => ν σ * μ τ)
      (fun τ _ => mul_nonneg (hν.1 σ) (hμ.1 τ)) hσ
  have hsplit : ∑ σ : α, ν σ * μ σ = ν s * μ s + ∑ σ ∈ E, ν σ * μ σ :=
    (Finset.add_sum_erase Finset.univ (fun σ => ν σ * μ σ) (Finset.mem_univ s)).symm
  have hle : ∑ σ : α, ν σ * μ σ ≤ ν s * μ s + (1 - ν s) * (1 - μ s) := by
    rw [hsplit, ← hsum_ν, ← hsum_μ]
    linarith
  have hind : ν s * (1 - μ s) + (1 - ν s) * μ s ≤ 1 - ∑ σ : α, ν σ * μ σ := by linarith
  have hnn : 0 ≤ 1 - ∑ σ : α, ν σ * μ σ := by nlinarith [hν.1 s, hμ.1 s]
  exact ⟨hind, hnn⟩

lemma fin_sum_sub_telescope {N : ℕ} (f : Fin (N + 1) → ℝ) :
    ∑ t : Fin N, (f t.castSucc - f t.succ) = f 0 - f (Fin.last N) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun i : Fin (N + 1) => f i.castSucc)
    have hcongr : ∑ i : Fin N, (f i.castSucc.castSucc - f i.castSucc.succ) =
        f 0 - f (Fin.last N).castSucc := by
      simpa using hih
    have hlast : (Fin.last N).castSucc = (Fin.last N).castSucc := rfl
    rw [hcongr]
    simp only [Fin.succ_last]
    ring

lemma leakyEdgeCatch_sum_ge_one {N M : ℕ} {sys : TransitionSystem N}
    (D : LeakyStrategy sys M) :
    1 ≤ ∑ t : Fin N, leakyEdgeCatch D t := by
  unfold leakyEdgeCatch
  rw [Finset.sum_comm]
  calc (1 : ℝ) = ∑ m : Fin M, D.weight m * 1 := by
        simp only [mul_one]; exact D.weight_dist.2.symm
    _ ≤ ∑ m : Fin M, ∑ t : Fin N,
          D.weight m * (1 - ∑ σ : sys.Alphabet t.succ,
            pushforward (sys.step t) (D.marginal m t.castSucc) σ *
              D.marginal m t.succ σ) := by
        apply Finset.sum_le_sum
        intro m _
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (D.weight_dist.1 m)
        have htele := fin_sum_sub_telescope (fun i : Fin (N + 1) => D.marginal m i (sys.trueState i))
        rw [D.honest_start m, D.false_end m, sub_zero] at htele
        rw [← htele]
        apply Finset.sum_le_sum
        intro t _
        have hpf := pushforward_isFiniteDist (sys.step t) (D.marginal_dist m t.castSucc)
        have hind := (cond_catch_ge_indicator hpf (D.marginal_dist m t.succ) (sys.trueState t.succ)).1
        have hz_ge := pushforward_trueState_ge sys t (D.marginal_dist m t.castSucc).1
        have hz_le1 : pushforward (sys.step t) (D.marginal m t.castSucc) (sys.trueState t.succ) ≤ 1 := by
          rw [← hpf.2]
          exact Finset.single_le_sum (fun x _ => hpf.1 x) (Finset.mem_univ _)
        have ha'_nn : 0 ≤ D.marginal m t.succ (sys.trueState t.succ) :=
          (D.marginal_dist m t.succ).1 _
        nlinarith

/-- **Theorem 2.3(1) (Universal Leaky-Isolation Lower Bound)**: For every `N ≥ 1`, `M ≥ 1`,
every finite-alphabet deterministic transition system `sys : TransitionSystem N`, and every
`M`-state leaky-isolation strategy `D : LeakyStrategy sys M`, there exists an edge `t : Fin N`
such that `max (1 / N) (1 / (2 * M)) ≤ leakyEdgeCatch D t`. -/
theorem leaky_isolation_lower_bound {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (sys : TransitionSystem N) (D : LeakyStrategy sys M) :
    ∃ t : Fin N, max (1 / (N : ℝ)) (1 / (2 * (M : ℝ))) ≤ leakyEdgeCatch D t := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hFinN_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hFinM_ne : (Finset.univ : Finset (Fin M)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨tMax, _, htMax⟩ := Finset.exists_max_image Finset.univ (leakyEdgeCatch D) hFinN_ne
  refine ⟨tMax, max_le ?_ ?_⟩
  · -- `1 / N ≤ leakyEdgeCatch D tMax`
    have hsum := leakyEdgeCatch_sum_ge_one D
    have hle : ∑ t : Fin N, leakyEdgeCatch D t ≤ (N : ℝ) * leakyEdgeCatch D tMax := by
      calc ∑ t : Fin N, leakyEdgeCatch D t
          ≤ ∑ _t : Fin N, leakyEdgeCatch D tMax :=
            Finset.sum_le_sum (fun t _ => htMax t (Finset.mem_univ t))
        _ = (N : ℝ) * leakyEdgeCatch D tMax := by simp
    rw [div_le_iff₀ hN_pos]
    linarith
  · -- `1 / (2 * M) ≤ leakyEdgeCatch D tMax`
    obtain ⟨mMax, _, hmMax⟩ := Finset.exists_max_image Finset.univ D.weight hFinM_ne
    have hw_ge : 1 / (M : ℝ) ≤ D.weight mMax := by
      have hle : ∑ m : Fin M, D.weight m ≤ (M : ℝ) * D.weight mMax := by
        calc ∑ m : Fin M, D.weight m
            ≤ ∑ _m : Fin M, D.weight mMax :=
              Finset.sum_le_sum (fun m _ => hmMax m (Finset.mem_univ m))
          _ = (M : ℝ) * D.weight mMax := by simp
      rw [D.weight_dist.2] at hle
      rw [div_le_iff₀ hM_pos]
      linarith
    let S : Finset (Fin (N + 1)) :=
      Finset.univ.filter (fun i : Fin (N + 1) => D.marginal mMax i (sys.trueState i) ≤ 1 / 2)
    have hSne : S.Nonempty := by
      refine ⟨Fin.last N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [D.false_end mMax]; norm_num
    set k : Fin (N + 1) := S.min' hSne
    have hk_mem : k ∈ S := Finset.min'_mem S hSne
    have hk_le_half : D.marginal mMax k (sys.trueState k) ≤ 1 / 2 :=
      (Finset.mem_filter.mp hk_mem).2
    have hk_pos : 0 < k.val := by
      by_contra h0
      have hk0 : k = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      rw [hk0, D.honest_start mMax] at hk_le_half
      norm_num at hk_le_half
    let tCross : Fin N := ⟨k.val - 1, by omega⟩
    have ht_succ : tCross.succ = k := Fin.ext (by simp [tCross]; omega)
    have ht_cast_lt : tCross.castSucc < k := by
      show tCross.castSucc.val < k.val
      simp only [tCross, Fin.val_castSucc]; omega
    have ht_cast_gt_half : 1 / 2 < D.marginal mMax tCross.castSucc (sys.trueState tCross.castSucc) := by
      by_contra hle
      push Not at hle
      have hmem : tCross.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      have hmin := Finset.min'_le S tCross.castSucc hmem
      exact not_lt_of_ge hmin ht_cast_lt
    have hcatch_cross : 1 / (2 * (M : ℝ)) ≤ leakyEdgeCatch D tCross := by
      unfold leakyEdgeCatch
      have hsingle := Finset.single_le_sum
        (f := fun m : Fin M => D.weight m *
          (1 - ∑ σ : sys.Alphabet tCross.succ,
            pushforward (sys.step tCross) (D.marginal m tCross.castSucc) σ *
              D.marginal m tCross.succ σ))
        (fun m _ => mul_nonneg (D.weight_dist.1 m)
          (cond_catch_ge_indicator
            (pushforward_isFiniteDist (sys.step tCross) (D.marginal_dist m tCross.castSucc))
            (D.marginal_dist m tCross.succ) (sys.trueState tCross.succ)).2)
        (Finset.mem_univ mMax)
      have hpf := pushforward_isFiniteDist (sys.step tCross) (D.marginal_dist mMax tCross.castSucc)
      have hind := (cond_catch_ge_indicator hpf (D.marginal_dist mMax tCross.succ)
        (sys.trueState tCross.succ)).1
      have hz_ge := pushforward_trueState_ge sys tCross (D.marginal_dist mMax tCross.castSucc).1
      have ha'_le : D.marginal mMax tCross.succ (sys.trueState tCross.succ) ≤ 1 / 2 := by
        rwa [ht_succ]
      have hhalf : 1 / 2 ≤ 1 - ∑ σ : sys.Alphabet tCross.succ,
          pushforward (sys.step tCross) (D.marginal mMax tCross.castSucc) σ *
            D.marginal mMax tCross.succ σ := by
        nlinarith
      have h1 : 1 / (2 * (M : ℝ)) ≤ D.weight mMax * (1 / 2) := by
        have heq : 1 / (2 * (M : ℝ)) = (1 / (M : ℝ)) * (1 / 2) := by ring
        rw [heq]; linarith
      have h2 : D.weight mMax * (1 / 2) ≤ D.weight mMax *
          (1 - ∑ σ : sys.Alphabet tCross.succ,
            pushforward (sys.step tCross) (D.marginal mMax tCross.castSucc) σ *
              D.marginal mMax tCross.succ σ) :=
        mul_le_mul_of_nonneg_left hhalf (D.weight_dist.1 mMax)
      linarith
    exact le_trans hcatch_cross (htMax tCross (Finset.mem_univ tCross))

/-- Two-point marginal supported on `{sys.trueState t, y t}` with false probability `p t`. -/
def twoPointMarg {N : ℕ} (sys : TransitionSystem N)
    (y : ∀ t : Fin (N + 1), sys.Alphabet t) (p : Fin (N + 1) → ℝ)
    (t : Fin (N + 1)) (σ : sys.Alphabet t) : ℝ :=
  if σ = sys.trueState t then 1 - p t else if σ = y t then p t else 0

lemma twoPointMarg_isFiniteDist {N : ℕ} (sys : TransitionSystem N)
    (y : ∀ t : Fin (N + 1), sys.Alphabet t) (hy : ∀ t, y t ≠ sys.trueState t)
    {p : Fin (N + 1) → ℝ} (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (t : Fin (N + 1)) :
    IsFiniteDist (twoPointMarg sys y p t) := by
  refine ⟨fun σ => ?_, ?_⟩
  · unfold twoPointMarg
    split_ifs <;> linarith [(hp t).1, (hp t).2]
  · unfold twoPointMarg
    have hsplit : ∑ σ : sys.Alphabet t,
        (if σ = sys.trueState t then 1 - p t else if σ = y t then p t else 0) =
        (1 - p t) + ∑ σ ∈ Finset.univ.erase (sys.trueState t),
          (if σ = sys.trueState t then 1 - p t else if σ = y t then p t else 0) := by
      have h := (Finset.add_sum_erase Finset.univ
        (fun σ => if σ = sys.trueState t then 1 - p t else if σ = y t then p t else 0)
        (Finset.mem_univ (sys.trueState t))).symm
      simpa only [↓reduceIte] using h
    rw [hsplit]
    have hmem : y t ∈ Finset.univ.erase (sys.trueState t) :=
      Finset.mem_erase.mpr ⟨hy t, Finset.mem_univ _⟩
    have h2 : ∑ σ ∈ Finset.univ.erase (sys.trueState t),
        (if σ = sys.trueState t then 1 - p t else if σ = y t then p t else 0) = p t := by
      rw [Finset.sum_eq_single (y t)]
      · simp [hy t]
      · intro b hb hne
        have hne1 : b ≠ sys.trueState t := (Finset.mem_erase.mp hb).1
        simp [hne1, hne]
      · intro hnot; exact absurd hmem hnot
    rw [h2]; ring

lemma twoPointMarg_cond_catch {N : ℕ} (sys : TransitionSystem N)
    (y : ∀ t : Fin (N + 1), sys.Alphabet t)
    (hy_ne : ∀ t, y t ≠ sys.trueState t)
    (hy_step : ∀ t : Fin N, sys.step t (y t.castSucc) = y t.succ)
    (p : Fin (N + 1) → ℝ) (t : Fin N) :
    1 - ∑ σ : sys.Alphabet t.succ,
      pushforward (sys.step t) (twoPointMarg sys y p t.castSucc) σ *
        twoPointMarg sys y p t.succ σ =
      cNeq (p t.castSucc) (p t.succ) := by
  have hpf : ∀ σ : sys.Alphabet t.succ,
      pushforward (sys.step t) (twoPointMarg sys y p t.castSucc) σ =
        if σ = sys.trueState t.succ then 1 - p t.castSucc
        else if σ = y t.succ then p t.castSucc else 0 := by
    intro σ
    unfold pushforward twoPointMarg
    have h1 : ∑ x : sys.Alphabet t.castSucc,
        (if sys.step t x = σ then
          if x = sys.trueState t.castSucc then 1 - p t.castSucc
          else if x = y t.castSucc then p t.castSucc else 0
        else 0) =
        (if sys.step t (sys.trueState t.castSucc) = σ then 1 - p t.castSucc else 0) +
        (if sys.step t (y t.castSucc) = σ then p t.castSucc else 0) := by
      have hsplit := (Finset.add_sum_erase Finset.univ
        (fun x : sys.Alphabet t.castSucc =>
          if sys.step t x = σ then
            if x = sys.trueState t.castSucc then 1 - p t.castSucc
            else if x = y t.castSucc then p t.castSucc else 0
          else 0)
        (Finset.mem_univ (sys.trueState t.castSucc))).symm
      rw [hsplit]
      simp only [↓reduceIte]
      congr 1
      have hmem : y t.castSucc ∈ Finset.univ.erase (sys.trueState t.castSucc) :=
        Finset.mem_erase.mpr ⟨hy_ne t.castSucc, Finset.mem_univ _⟩
      rw [Finset.sum_eq_single (y t.castSucc)]
      · simp [hy_ne t.castSucc]
      · intro b hb hne
        have hne1 : b ≠ sys.trueState t.castSucc := (Finset.mem_erase.mp hb).1
        simp [hne1, hne]
      · intro hnot; exact absurd hmem hnot
    rw [h1, sys.step_trueState t, hy_step t]
    by_cases hs : σ = sys.trueState t.succ
    · subst hs
      have hne : y t.succ ≠ sys.trueState t.succ := hy_ne t.succ
      simp [hne]
    · by_cases hy : σ = y t.succ
      · subst hy
        have hne : sys.trueState t.succ ≠ y t.succ := (hy_ne t.succ).symm
        simp [hne, hy_ne t.succ]
      · have h1' : sys.trueState t.succ ≠ σ := Ne.symm hs
        have h2' : y t.succ ≠ σ := Ne.symm hy
        simp [hs, hy, h1', h2']
  have hsum : ∑ σ : sys.Alphabet t.succ,
      pushforward (sys.step t) (twoPointMarg sys y p t.castSucc) σ *
        twoPointMarg sys y p t.succ σ =
      (1 - p t.castSucc) * (1 - p t.succ) + p t.castSucc * p t.succ := by
    have hcongr : ∀ σ : sys.Alphabet t.succ,
        pushforward (sys.step t) (twoPointMarg sys y p t.castSucc) σ *
          twoPointMarg sys y p t.succ σ =
        (if σ = sys.trueState t.succ then (1 - p t.castSucc) * (1 - p t.succ)
         else if σ = y t.succ then p t.castSucc * p t.succ else 0) := by
      intro σ
      rw [hpf σ]
      unfold twoPointMarg
      split_ifs <;> ring
    simp_rw [hcongr]
    have hsplit := (Finset.add_sum_erase Finset.univ
      (fun σ : sys.Alphabet t.succ =>
        if σ = sys.trueState t.succ then (1 - p t.castSucc) * (1 - p t.succ)
        else if σ = y t.succ then p t.castSucc * p t.succ else 0)
      (Finset.mem_univ (sys.trueState t.succ))).symm
    rw [hsplit]
    simp only [↓reduceIte]
    congr 1
    have hmem : y t.succ ∈ Finset.univ.erase (sys.trueState t.succ) :=
      Finset.mem_erase.mpr ⟨hy_ne t.succ, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single (y t.succ)]
    · simp [hy_ne t.succ]
    · intro b hb hne
      have hne1 : b ≠ sys.trueState t.succ := (Finset.mem_erase.mp hb).1
      simp [hne1, hne]
    · intro hnot; exact absurd hmem hnot
  rw [hsum]
  unfold cNeq
  ring

/-- Singleton jump profile at edge `e`: `0` on `≤ e`, `1` on `> e`. -/
def singProf {N : ℕ} (e : ℕ) (i : Fin (N + 1)) : ℝ :=
  if i.val ≤ e then 0 else 1

/-- Pair jump profile at edges `e, e + 1`: `0` on `≤ e`, `1/2` at `e + 1`, `1` on `≥ e + 2`. -/
noncomputable def pairProf {N : ℕ} (e : ℕ) (i : Fin (N + 1)) : ℝ :=
  if i.val ≤ e then 0 else if i.val = e + 1 then 1 / 2 else 1

lemma singProf_cNeq {N : ℕ} (e : ℕ) (t : Fin N) :
    cNeq (singProf e t.castSucc) (singProf e t.succ) = if t.val = e then 1 else 0 := by
  unfold singProf cNeq
  simp only [Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | omega | norm_num

lemma pairProf_cNeq {N : ℕ} (e : ℕ) (t : Fin N) :
    cNeq (pairProf e t.castSucc) (pairProf e t.succ) =
      if t.val = e ∨ t.val = e + 1 then 1 / 2 else 0 := by
  unfold pairProf cNeq
  simp only [Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | omega | norm_num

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
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  -- Helper to assemble a `LeakyStrategy` from weights and binary profiles
  have mkStrat : ∀ (w : Fin M → ℝ) (hw : IsFiniteDist w)
      (prof : Fin M → Fin (N + 1) → ℝ)
      (hprof_rng : ∀ m i, 0 ≤ prof m i ∧ prof m i ≤ 1)
      (hprof_0 : ∀ m, prof m 0 = 0)
      (hprof_N : ∀ m, prof m (Fin.last N) = 1),
      ∃ D : LeakyStrategy sys M,
        ∀ t : Fin N, leakyEdgeCatch D t =
          ∑ m : Fin M, w m * cNeq (prof m t.castSucc) (prof m t.succ) := by
    intro w hw prof hprof_rng hprof_0 hprof_N
    refine ⟨{
      weight := w
      weight_dist := hw
      marginal := fun m t => twoPointMarg sys y (prof m) t
      marginal_dist := fun m t => twoPointMarg_isFiniteDist sys y hy_ne (hprof_rng m) t
      honest_start := fun m => by simp [twoPointMarg, hprof_0 m]
      false_end := fun m => by simp [twoPointMarg, hprof_N m]
    }, fun t => ?_⟩
    unfold leakyEdgeCatch
    apply Finset.sum_congr rfl
    intro m _
    rw [twoPointMarg_cond_catch sys y hy_ne hy_step]
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: 3-case exact tightness construction
    by_cases hcase1 : 2 * M ≤ N
    · -- Case 1: `2 * M ≤ N`, value `1 / (2 * M)`
      have hmax : max (1 / (N : ℝ)) (1 / (2 * (M : ℝ))) = 1 / (2 * (M : ℝ)) := by
        apply max_eq_right
        have hle : (2 * (M : ℝ)) ≤ (N : ℝ) := by exact_mod_cast hcase1
        exact one_div_le_one_div_of_le (by positivity) hle
      rw [hmax]
      let w : Fin M → ℝ := fun _ => 1 / (M : ℝ)
      have hw : IsFiniteDist w := by
        refine ⟨fun _ => by positivity, ?_⟩
        simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      let prof : Fin M → Fin (N + 1) → ℝ := fun m => pairProf (2 * m.val)
      obtain ⟨D, hD⟩ := mkStrat w hw prof
        (fun m i => by unfold prof pairProf; split_ifs <;> norm_num)
        (fun m => by simp [prof, pairProf])
        (fun m => by
          have hm : 2 * m.val + 1 < N := by omega
          simp only [prof, pairProf, Fin.val_last]
          split_ifs <;> first | omega | rfl)
      have hval : ∀ t : Fin N,
          leakyEdgeCatch D t = if t.val < 2 * M then 1 / (2 * (M : ℝ)) else 0 := by
        intro t
        rw [hD t]
        simp_rw [prof, pairProf_cNeq]
        by_cases hlt : t.val < 2 * M
        · simp only [hlt, ↓reduceIte]
          let m0 : Fin M := ⟨t.val / 2, by omega⟩
          rw [Finset.sum_eq_single m0]
          · have hcond : t.val = 2 * m0.val ∨ t.val = 2 * m0.val + 1 := by
              simp only [m0]; omega
            simp only [hcond, ↓reduceIte, w]; ring
          · intro m _ hne
            have hnot : ¬ (t.val = 2 * m.val ∨ t.val = 2 * m.val + 1) := by
              intro hor
              apply hne
              apply Fin.ext
              simp only [m0]; omega
            simp [hnot]
          · intro hnot; exact absurd (Finset.mem_univ m0) hnot
        · simp only [hlt, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro m _
          have hnot : ¬ (t.val = 2 * m.val ∨ t.val = 2 * m.val + 1) := by omega
          simp [hnot]
      refine ⟨D, fun t => ?_, ⟨⟨0, by omega⟩, ?_⟩⟩
      · rw [hval t]; split_ifs
        · exact le_rfl
        · positivity
      · rw [hval ⟨0, by omega⟩]; simp [show 0 < 2 * M by omega]
    · by_cases hcase2 : M ≤ N
      · -- Case 2: `M ≤ N < 2 * M`, value `1 / N`
        have hlt2M : N < 2 * M := by omega
        have hmax : max (1 / (N : ℝ)) (1 / (2 * (M : ℝ))) = 1 / (N : ℝ) := by
          apply max_eq_left
          have hle : (N : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (le_of_lt hlt2M)
          exact one_div_le_one_div_of_le hN_pos hle
        rw [hmax]
        set A : ℕ := N - M
        let w : Fin M → ℝ := fun m => if m.val < A then 2 / (N : ℝ) else 1 / (N : ℝ)
        have hw : IsFiniteDist w := by
          refine ⟨fun m => by unfold w; split_ifs <;> positivity, ?_⟩
          have hsplit : ∑ m : Fin M, w m =
              (∑ m ∈ Finset.univ.filter (fun m : Fin M => m.val < A), (2 / (N : ℝ))) +
              (∑ m ∈ Finset.univ.filter (fun m : Fin M => ¬ m.val < A), (1 / (N : ℝ))) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin M => m.val < A) w]
            congr 1
            · apply Finset.sum_congr rfl; intro m hm; simp [w, (Finset.mem_filter.mp hm).2]
            · apply Finset.sum_congr rfl; intro m hm; simp [w, (Finset.mem_filter.mp hm).2]
          rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          have hcard1 : (Finset.univ.filter (fun m : Fin M => m.val < A)).card = A := by
            have hbij : Finset.univ.filter (fun m : Fin M => m.val < A) =
                (Finset.range A).attach.image (fun x => (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin M)) := by
              ext m
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              constructor
              · intro hm; exact ⟨m.val, hm, rfl⟩
              · rintro ⟨a, ha, rfl⟩; exact ha
            rw [hbij, Finset.card_image_of_injective]
            · simp
            · intro x y hxy; apply Subtype.ext; exact congrArg Fin.val hxy
          have hcard2 : (Finset.univ.filter (fun m : Fin M => ¬ m.val < A)).card = M - A := by
            have htot := Finset.sum_filter_add_sum_filter_not
              (s := (Finset.univ : Finset (Fin M))) (p := fun m : Fin M => m.val < A)
              (f := fun _ => (1 : ℕ))
            simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at htot
            omega
          rw [hcard1, hcard2]
          have hcast : ((A : ℝ) * 2 + ((M - A : ℕ) : ℝ)) = (N : ℝ) := by
            have hnat : A * 2 + (M - A) = N := by omega
            exact_mod_cast hnat
          calc (A : ℝ) * (2 / (N : ℝ)) + ((M - A : ℕ) : ℝ) * (1 / (N : ℝ))
              = ((A : ℝ) * 2 + ((M - A : ℕ) : ℝ)) / (N : ℝ) := by ring
            _ = (N : ℝ) / (N : ℝ) := by rw [hcast]
            _ = 1 := div_self (ne_of_gt hN_pos)
        let prof : Fin M → Fin (N + 1) → ℝ := fun m =>
          if m.val < A then pairProf (2 * m.val) else singProf (A + m.val)
        obtain ⟨D, hD⟩ := mkStrat w hw prof
          (fun m i => by
            unfold prof
            split_ifs
            · unfold pairProf; split_ifs <;> norm_num
            · unfold singProf; split_ifs <;> norm_num)
          (fun m => by unfold prof; split_ifs <;> simp [pairProf, singProf])
          (fun m => by
            unfold prof
            split_ifs with hm
            · simp only [pairProf, Fin.val_last]
              split_ifs <;> first | omega | rfl
            · simp only [singProf, Fin.val_last]
              split_ifs <;> first | omega | rfl)
        have hval : ∀ t : Fin N, leakyEdgeCatch D t = 1 / (N : ℝ) := by
          intro t
          rw [hD t]
          by_cases ht : t.val < 2 * A
          · let m0 : Fin M := ⟨t.val / 2, by omega⟩
            rw [Finset.sum_eq_single m0]
            · have hm0 : m0.val < A := by simp only [m0]; omega
              simp only [w, prof, hm0, ↓reduceIte, pairProf_cNeq]
              have hor : t.val = 2 * m0.val ∨ t.val = 2 * m0.val + 1 := by
                simp only [m0]; omega
              simp only [hor, ↓reduceIte]; ring
            · intro m _ hne
              by_cases hm : m.val < A
              · simp only [prof, hm, ↓reduceIte, pairProf_cNeq]
                have hnot : ¬ (t.val = 2 * m.val ∨ t.val = 2 * m.val + 1) := by
                  intro hor; apply hne; apply Fin.ext; simp only [m0]; omega
                simp [hnot]
              · simp only [prof, hm, ↓reduceIte, singProf_cNeq]
                have hnot : t.val ≠ A + m.val := by omega
                simp [hnot]
            · intro hnot; exact absurd (Finset.mem_univ m0) hnot
          · let m0 : Fin M := ⟨t.val - A, by omega⟩
            rw [Finset.sum_eq_single m0]
            · have hm0 : ¬ m0.val < A := by simp only [m0]; omega
              simp only [w, prof, hm0, ↓reduceIte, singProf_cNeq]
              have heq : t.val = A + m0.val := by simp only [m0]; omega
              simp [heq]
            · intro m _ hne
              by_cases hm : m.val < A
              · simp only [prof, hm, ↓reduceIte, pairProf_cNeq]
                have hnot : ¬ (t.val = 2 * m.val ∨ t.val = 2 * m.val + 1) := by omega
                simp [hnot]
              · simp only [prof, hm, ↓reduceIte, singProf_cNeq]
                have hnot : t.val ≠ A + m.val := by
                  intro heq; apply hne; apply Fin.ext; simp only [m0]; omega
                simp [hnot]
            · intro hnot; exact absurd (Finset.mem_univ m0) hnot
        exact ⟨D, fun t => by rw [hval t], ⟨⟨0, by omega⟩, hval ⟨0, by omega⟩⟩⟩
      · -- Case 3: `N < M`, value `1 / N`
        have hN_lt_M : N < M := by omega
        have hmax : max (1 / (N : ℝ)) (1 / (2 * (M : ℝ))) = 1 / (N : ℝ) := by
          apply max_eq_left
          have hle : (N : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * M)
          exact one_div_le_one_div_of_le hN_pos hle
        rw [hmax]
        let w : Fin M → ℝ := fun m => if m.val < N then 1 / (N : ℝ) else 0
        have hw : IsFiniteDist w := by
          refine ⟨fun m => by unfold w; split_ifs <;> positivity, ?_⟩
          have hfilter : ∑ m : Fin M, w m =
              ∑ m ∈ Finset.univ.filter (fun m : Fin M => m.val < N), (1 / (N : ℝ)) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin M => m.val < N) w]
            have h0 : ∑ m ∈ Finset.univ.filter (fun m : Fin M => ¬ m.val < N), w m = 0 := by
              apply Finset.sum_eq_zero; intro m hm; simp [w, (Finset.mem_filter.mp hm).2]
            rw [h0, add_zero]
            apply Finset.sum_congr rfl; intro m hm; simp [w, (Finset.mem_filter.mp hm).2]
          rw [hfilter, Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter (fun m : Fin M => m.val < N)).card = N := by
            have hbij : Finset.univ.filter (fun m : Fin M => m.val < N) =
                (Finset.range N).attach.image (fun x => (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin M)) := by
              ext m
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              constructor
              · intro hm; exact ⟨m.val, hm, rfl⟩
              · rintro ⟨a, ha, rfl⟩; exact ha
            rw [hbij, Finset.card_image_of_injective]
            · simp
            · intro x y hxy; apply Subtype.ext; exact congrArg Fin.val hxy
          rw [hcard]; field_simp
        let prof : Fin M → Fin (N + 1) → ℝ := fun m =>
          if m.val < N then singProf m.val else singProf 0
        obtain ⟨D, hD⟩ := mkStrat w hw prof
          (fun m i => by unfold prof; split_ifs <;> (unfold singProf; split_ifs <;> norm_num))
          (fun m => by unfold prof; split_ifs <;> simp [singProf])
          (fun m => by
            unfold prof
            split_ifs with hm
            · simp only [singProf, Fin.val_last]; split_ifs <;> first | omega | rfl
            · simp only [singProf, Fin.val_last]; split_ifs <;> first | omega | rfl)
        have hval : ∀ t : Fin N, leakyEdgeCatch D t = 1 / (N : ℝ) := by
          intro t
          rw [hD t]
          let m0 : Fin M := ⟨t.val, by omega⟩
          rw [Finset.sum_eq_single m0]
          · have hm0 : m0.val < N := by simp only [m0]; omega
            simp only [w, prof, hm0, ↓reduceIte, singProf_cNeq]
            simp [m0]
          · intro m _ hne
            by_cases hm : m.val < N
            · simp only [w, prof, hm, ↓reduceIte, singProf_cNeq]
              have hnot : t.val ≠ m.val := by
                intro heq; apply hne; apply Fin.ext; simp only [m0]; exact heq.symm
              simp [hnot]
            · simp [w, hm]
          · intro hnot; exact absurd (Finset.mem_univ m0) hnot
        exact ⟨D, fun t => by rw [hval t], ⟨⟨0, by omega⟩, hval ⟨0, by omega⟩⟩⟩
  · -- Part 2: Judge-first uniform lower bound `≥ 1 / N`
    intro D
    rw [← Finset.mul_sum]
    have hsum := leakyEdgeCatch_sum_ge_one D
    have hpos : 0 ≤ 1 / (N : ℝ) := by positivity
    nlinarith
  · -- Part 3: Judge-first upper bound `≤ 1 / N` against any edge distribution `π`
    intro π hπ
    have hFinN_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨tMin, _, htMin⟩ := Finset.exists_min_image Finset.univ π hFinN_ne
    have hπ_min : π tMin ≤ 1 / (N : ℝ) := by
      have hge : (N : ℝ) * π tMin ≤ ∑ t : Fin N, π t := by
        calc (N : ℝ) * π tMin = ∑ _t : Fin N, π tMin := by simp
          _ ≤ ∑ t : Fin N, π t := Finset.sum_le_sum (fun t _ => htMin t (Finset.mem_univ t))
      rw [hπ.2] at hge
      rw [le_div_iff₀ hN_pos]
      linarith
    let m0 : Fin M := ⟨0, by omega⟩
    let w : Fin M → ℝ := fun m => if m = m0 then 1 else 0
    have hw : IsFiniteDist w := by
      refine ⟨fun m => by unfold w; split_ifs <;> norm_num, ?_⟩
      simp [w]
    let prof : Fin M → Fin (N + 1) → ℝ := fun _ => singProf tMin.val
    obtain ⟨D, hD⟩ := mkStrat w hw prof
      (fun _ i => by unfold prof singProf; split_ifs <;> norm_num)
      (fun _ => by simp [prof, singProf])
      (fun _ => by
        simp only [prof, singProf, Fin.val_last]
        split_ifs <;> first | omega | rfl)
    refine ⟨D, ?_⟩
    have hcatch : ∀ t : Fin N, leakyEdgeCatch D t = if t = tMin then 1 else 0 := by
      intro t
      rw [hD t]
      rw [Finset.sum_eq_single m0]
      · simp only [w, prof, ↓reduceIte, one_mul, singProf_cNeq]
        by_cases h : t = tMin
        · subst h; simp
        · have hne : t.val ≠ tMin.val := fun hv => h (Fin.ext hv)
          simp [h, hne]
      · intro m _ hne; simp [w, hne]
      · intro hnot; exact absurd (Finset.mem_univ m0) hnot
    simp_rw [hcatch]
    have hsum : ∑ t : Fin N, π t * (if t = tMin then 1 else 0) = π tMin := by
      rw [Finset.sum_eq_single tMin]
      · simp
      · intro t _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ tMin) hnot
    rw [hsum]
    exact hπ_min

end CrossExamDebateCollapse
