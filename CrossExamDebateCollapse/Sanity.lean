/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CrossExamDebateCollapse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sanity Tests and Hypothesis-Satisfiability Witnesses (`CrossExamDebateCollapse.Sanity`)

Affirmative and negative unit tests for every public definition in `Challenge.lean`
(`majProb`, `cNeq`, `cDir`, `IsProverVec`, `evalBS`, `evalBSSched`, `minimaxBS`,
`evalBSThresh`, `minimaxBSThresh`, `IsFiniteDist`, `pushforward`, `TransitionSystem`,
`LeakyStrategy`, `leakyEdgeCatch`, `TreeNode` and its accessors, `btTrans`, `btDist`,
`btLocalCatch`, `btExpectedCatch`, `btStepQueries`), plus explicit hypothesis-satisfiability
witnesses for every binder-bearing compared theorem in `Challenge.lean`.
-/

@[expose] public section

namespace CrossExamDebateCollapse.Sanity

open CrossExamDebateCollapse

/-! ### 1. `majProb` affirmative & negative tests (`r = 1, 2, 3`) -/

theorem majProb_r1_half : majProb 1 (1 / 2) = 1 / 2 := by
  rw [majProb_one]

theorem majProb_r2_three_eighths : majProb 2 (3 / 8) = 81 / 256 :=
  majProb_two_three_eighths

theorem majProb_r3_quarter : majProb 3 (1 / 4) = 53 / 512 :=
  majProb_three_quarter

theorem majProb_r2_ne_identity : majProb 2 (3 / 8) ≠ 3 / 8 := by
  rw [majProb_two_three_eighths]; norm_num

/-! ### 2. `cNeq` and `cDir` affirmative & negative tests -/

theorem cNeq_zero_one : cNeq 0 1 = 1 := by
  unfold cNeq; norm_num

theorem cNeq_one_zero_ne_zero : cNeq 1 0 ≠ 0 := by
  unfold cNeq; norm_num

theorem cDir_zero_one : cDir 0 1 = 1 := by
  unfold cDir; norm_num

theorem cDir_one_zero_eq_zero : cDir 1 0 = 0 := by
  unfold cDir; norm_num

theorem cDir_ne_cNeq_one_zero : cDir 1 0 ≠ cNeq 1 0 := by
  unfold cDir cNeq; norm_num

/-! ### 3. `IsProverVec` affirmative & negative tests -/

theorem isProverVec_d1_valid :
    IsProverVec 2 0 1 (fun i => if i = 0 then 0 else if i = 1 then 1 / 2 else 1) := by
  refine ⟨fun i _ => ?_, by simp, by simp⟩
  dsimp only
  split_ifs <;> norm_num

theorem not_isProverVec_out_of_range :
    ¬ IsProverVec 2 0 1 (fun i => if i = 0 then 0 else if i = 1 then 2 else 1) := by
  rintro ⟨hrng, _, _⟩
  have h1 := hrng 1 (by norm_num)
  norm_num at h1

theorem not_isProverVec_bad_endpoint :
    ¬ IsProverVec 2 0 1 (fun _ => 0) := by
  rintro ⟨_, _, h2⟩
  norm_num at h2

/-! ### 4. `evalBS`, `evalBSSched`, `minimaxBS` affirmative & negative tests -/

theorem evalBS_d1_half :
    evalBS cDir 1 1 0 (fun i => if i = 0 then 0 else if i = 1 then 1 / 2 else 1) = 1 / 2 := by
  simp [evalBS, majProb_one, cDir]; norm_num

theorem evalBS_d2_paradox_ne_half :
    evalBS cDir 2 2 0 d2ParadoxWitness ≠ 1 / 2 := by
  simp only [evalBS, majProb_two, cDir, zero_add, pow_one, pow_zero]
  norm_num [d2ParadoxWitness]

theorem evalBSSched_const_eq_evalBS :
    evalBSSched cNeq (fun _ => 1) 1 0 0
      (fun i => if i = 0 then 0 else if i = 1 then 1 / 2 else 1) = 1 / 2 := by
  rw [← evalBS_eq_evalBSSched]
  simp [evalBS, majProb_one, cNeq]; norm_num

theorem evalBSSched_ne_zero :
    evalBSSched cNeq (fun _ => 1) 1 0 0
      (fun i => if i = 0 then 0 else if i = 1 then 1 / 2 else 1) ≠ 0 := by
  rw [evalBSSched_const_eq_evalBS]; norm_num

theorem minimaxBS_d2_dir_eq_third : minimaxBS cDir 1 2 0 1 = 1 / 3 :=
  exact_small_depth_values.2.2.1

theorem minimaxBS_d2_dir_ne_neq : minimaxBS cDir 1 2 0 1 ≠ minimaxBS cNeq 1 2 0 1 := by
  rw [exact_small_depth_values.2.2.1, exact_small_depth_values.2.2.2.1]
  norm_num

/-! ### 5. `evalBSThresh` and `minimaxBSThresh` affirmative & negative tests -/

theorem evalBSThresh_d2_quarter_delta :
    evalBSThresh cDir (fun _ _ => 1 / 2) 2 0 (threshWitness 2 (1 / 4)) = 9 / 16 := by
  have h := evalBSThresh_cDir_near_thresh (tie := fun _ _ => 1 / 2) (d := 2) le_rfl
    (δ := 1 / 4) (by norm_num) (p := threshWitness 2 (1 / 4))
    (by simp [threshWitness])
    (fun i hi2 hilt => by
      unfold threshWitness
      have h0 : i ≠ 0 := by omega
      have h1 : i ≠ 1 := by omega
      simp [h0, h1]
      intro h4; omega)
  rw [h]; norm_num

theorem evalBSThresh_d2_ne_quarter :
    evalBSThresh cDir (fun _ _ => 1 / 2) 2 0 (threshWitness 2 (1 / 4)) ≠ 1 / 4 := by
  rw [evalBSThresh_d2_quarter_delta]; norm_num

theorem minimaxBSThresh_d2_eq_quarter :
    minimaxBSThresh cDir (fun _ _ => 1 / 2) 2 0 1 = 1 / 4 :=
  (threshold_binary_search_eq_quarter (d := 2) le_rfl).1 (fun _ _ => 1 / 2)
    (fun _ _ => by norm_num)

theorem minimaxBSThresh_d2_ne_k1 :
    minimaxBSThresh cDir (fun _ _ => 1 / 2) 2 0 1 ≠ minimaxBS cDir 1 2 0 1 := by
  rw [minimaxBSThresh_d2_eq_quarter, exact_small_depth_values.2.2.1]; norm_num

/-! ### 6. `IsFiniteDist`, `pushforward`, `TransitionSystem`, `LeakyStrategy`, `leakyEdgeCatch` -/

theorem isFiniteDist_uniform_two : IsFiniteDist (![(1 / 2 : ℝ), 1 / 2]) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num

theorem not_isFiniteDist_neg : ¬ IsFiniteDist (![(-1 : ℝ), 2]) := by
  rintro ⟨hnn, _⟩
  have h0 := hnn 0
  norm_num at h0

theorem pushforward_bool_not :
    pushforward Bool.not (fun b : Bool => if b = false then (1 : ℝ) else 0) true = 1 := by
  unfold pushforward
  simp

theorem pushforward_bool_not_ne_zero :
    pushforward Bool.not (fun b : Bool => if b = false then (1 : ℝ) else 0) true ≠ 0 := by
  rw [pushforward_bool_not]; norm_num

/-- Canonical binary identity transition system on `{false, true}` of horizon `N`. -/
def binChainSys (N : ℕ) : TransitionSystem N where
  Alphabet := fun _ => Bool
  step := fun _ b => b
  trueState := fun _ => false
  step_trueState := fun _ => rfl

theorem binChainSys_step_true :
    TransitionSystem.step (binChainSys 2) 0 false = false := rfl

theorem binChainSys_false_ne_true :
    (true : TransitionSystem.Alphabet (binChainSys 2) 0) ≠
      TransitionSystem.trueState (binChainSys 2) 0 := by
  simp [binChainSys]

/-- Concrete 1-state leaky strategy on `binChainSys 2` with `(0, 1/2, 1)` catching at `1/2`. -/
noncomputable def sampleLeakyStrat : LeakyStrategy (binChainSys 2) 1 where
  weight := fun _ => 1
  weight_dist := ⟨fun _ => by norm_num, by simp⟩
  marginal := fun _ t => twoPointMarg (binChainSys 2) (fun _ => true) (pairProf 0) t
  marginal_dist := fun _ t =>
    twoPointMarg_isFiniteDist (binChainSys 2) (fun _ => true) (fun _ => by simp [binChainSys])
      (fun i => by unfold pairProf; split_ifs <;> norm_num) t
  honest_start := fun _ => by simp [twoPointMarg, pairProf]
  false_end := fun _ => by simp [twoPointMarg, pairProf]

theorem leakyStrategy_exists_binChain :
    Nonempty (LeakyStrategy (binChainSys 2) 1) :=
  ⟨sampleLeakyStrat⟩

theorem not_leakyStrategy_zero_states :
    ¬ Nonempty (LeakyStrategy (binChainSys 2) 0) := by
  rintro ⟨D⟩
  have h := D.weight_dist.2
  simp at h

theorem leakyEdgeCatch_sample_zero :
    leakyEdgeCatch sampleLeakyStrat 0 = 1 / 2 := by
  unfold leakyEdgeCatch
  simp only [Fin.sum_univ_one]
  change 1 * (1 - ∑ σ : (binChainSys 2).Alphabet (0 : Fin 2).succ,
    pushforward ((binChainSys 2).step 0)
      (twoPointMarg (binChainSys 2) (fun _ => true) (pairProf 0) (0 : Fin 2).castSucc) σ *
      twoPointMarg (binChainSys 2) (fun _ => true) (pairProf 0) (0 : Fin 2).succ σ) = 1 / 2
  rw [one_mul, twoPointMarg_cond_catch (binChainSys 2) (fun _ => true)
    (fun _ => by simp [binChainSys]) (fun _ => rfl)]
  rw [pairProf_cNeq]
  simp

theorem leakyEdgeCatch_sample_ne_zero :
    leakyEdgeCatch sampleLeakyStrat 0 ≠ 0 := by
  rw [leakyEdgeCatch_sample_zero]; norm_num

/-! ### 7. `TreeNode` and backtracking definitions affirmative & negative tests -/

theorem treeNode_root_d2_endpoints :
    (TreeNode.root 2).lo = 0 ∧ (TreeNode.root 2).hi = 4 ∧ (TreeNode.root 2).mid = 2 := by
  refine ⟨TreeNode.root_lo 2, by rw [TreeNode.root_hi]; norm_num,
    by rw [TreeNode.root_mid (by omega)]; norm_num⟩

theorem treeNode_root_d2_lo_ne_one :
    (TreeNode.root 2).lo ≠ 1 := by
  rw [TreeNode.root_lo]; norm_num

theorem treeNode_root_d2_hi_ne_zero :
    (TreeNode.root 2).hi ≠ 0 := by
  rw [TreeNode.root_hi]; norm_num

theorem treeNode_root_d2_mid_ne_zero :
    (TreeNode.root 2).mid ≠ 0 := by
  rw [TreeNode.root_mid (by omega)]; norm_num

theorem treeNode_rightChild_root_d2_lo :
    ((TreeNode.root 2).rightChild (by simp [TreeNode.root])).lo = 2 := by
  have h := (TreeNode.root 2).rightChild_endpoints (by simp [TreeNode.root])
  rw [h.1, TreeNode.root_mid (by omega)]; norm_num

theorem treeNode_root_parent_eq :
    (TreeNode.root 2).parent = TreeNode.root 2 :=
  TreeNode.root_parent 2

theorem treeNode_leftChild_parent_ne_self :
    ((TreeNode.root 2).leftChild (by simp [TreeNode.root])).parent ≠
      (TreeNode.root 2).leftChild (by simp [TreeNode.root]) := by
  intro h
  have hd := congrArg (fun u => u.depth.val) h
  rw [TreeNode.parent_depth (by simp [TreeNode.leftChild, TreeNode.root])] at hd
  simp [TreeNode.leftChild, TreeNode.root] at hd

theorem treeNode_decEq_root_self :
    instDecidableEqTreeNode.decEq (TreeNode.root 2) (TreeNode.root 2) = isTrue rfl :=
  rfl

theorem treeNode_children_distinct :
    (TreeNode.root 2).leftChild (by simp [TreeNode.root]) ≠
      (TreeNode.root 2).rightChild (by simp [TreeNode.root]) := by
  intro h
  have := congrArg (fun u => u.pos.val) h
  simp [TreeNode.leftChild, TreeNode.rightChild, TreeNode.root] at this

theorem treeNode_decEq_children_not_true :
    ¬ ∃ h, instDecidableEqTreeNode.decEq
      ((TreeNode.root 2).leftChild (by simp [TreeNode.root]))
      ((TreeNode.root 2).rightChild (by simp [TreeNode.root])) = isTrue h := by
  rintro ⟨h, _⟩
  exact treeNode_children_distinct h

theorem btTrans_root_d1_left :
    btTrans 1 (fun i => if i = 0 then 0 else if i = 1 then 1 / 2 else 1)
      (TreeNode.root 1) ((TreeNode.root 1).leftChild (by simp [TreeNode.root])) = 1 / 2 := by
  unfold btTrans
  have hlt : (TreeNode.root 1).depth.val < 1 := by simp [TreeNode.root]
  simp only [hlt, ↓reduceDIte, TreeNode.root_lo, TreeNode.root_hi, TreeNode.root_mid le_rfl]
  simp only [pow_one, Nat.sub_self, pow_zero, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide, show (1 : ℕ) ≠ 0 by decide,
    majProb_zero (by omega : 1 ≤ 3), majProb_one_arg (by omega : 1 ≤ 3),
    majProb_half (by omega : 1 ≤ 3)]
  have hneR : (TreeNode.root 1).leftChild hlt ≠ (TreeNode.root 1).rightChild hlt := by
    intro h; have := congrArg (fun u => u.pos.val) h
    simp [TreeNode.leftChild, TreeNode.rightChild, TreeNode.root] at this
  simp [hneR]

theorem btTrans_root_d1_self_zero :
    btTrans 1 (fun i => if i = 0 then 0 else if i = 1 then 1 / 2 else 1)
      (TreeNode.root 1) (TreeNode.root 1) = 0 := by
  unfold btTrans
  have hlt : (TreeNode.root 1).depth.val < 1 := by simp [TreeNode.root]
  simp only [hlt, ↓reduceDIte, TreeNode.root_lo, TreeNode.root_hi, TreeNode.root_mid le_rfl,
    TreeNode.root_parent]
  simp only [pow_one, Nat.sub_self, pow_zero, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide, show (1 : ℕ) ≠ 0 by decide,
    majProb_zero (by omega : 1 ≤ 3), majProb_one_arg (by omega : 1 ≤ 3),
    majProb_half (by omega : 1 ≤ 3)]
  have hneL : TreeNode.root 1 ≠ (TreeNode.root 1).leftChild hlt := by
    intro h; have := congrArg (fun u => u.depth.val) h
    simp [TreeNode.leftChild, TreeNode.root] at this
  have hneR : TreeNode.root 1 ≠ (TreeNode.root 1).rightChild hlt := by
    intro h; have := congrArg (fun u => u.depth.val) h
    simp [TreeNode.rightChild, TreeNode.root] at this
  simp [hneL, hneR]

theorem btTrans_root_d1_left_ne_zero :
    btTrans 1 (fun i => if i = 0 then 0 else if i = 1 then 1 / 2 else 1)
      (TreeNode.root 1) ((TreeNode.root 1).leftChild (by simp [TreeNode.root])) ≠ 0 := by
  rw [btTrans_root_d1_left]; norm_num

theorem btDist_zero_root :
    btDist 1 (fun _ => 0) 0 (TreeNode.root 1) = 1 := by
  simp [btDist]

theorem btDist_zero_root_ne_zero :
    btDist 1 (fun _ => 0) 0 (TreeNode.root 1) ≠ 0 := by
  simp [btDist]

theorem btDist_zero_nonroot :
    btDist 1 (fun _ => 0) 0 ((TreeNode.root 1).leftChild (by simp [TreeNode.root])) = 0 := by
  unfold btDist
  have hne : (TreeNode.root 1).leftChild (by simp [TreeNode.root]) ≠ TreeNode.root 1 := by
    intro h; have := congrArg (fun u => u.depth.val) h
    simp [TreeNode.leftChild, TreeNode.root] at this
  simp [hne]

theorem btLocalCatch_root_d1 :
    btLocalCatch cNeq (fun i => if i = 0 then 0 else if i = 1 then 1 / 2 else 1)
      (TreeNode.root 1) = 1 / 2 := by
  unfold btLocalCatch
  have hlt : (TreeNode.root 1).depth.val < 1 := by simp [TreeNode.root]
  simp only [hlt, ↓reduceIte, TreeNode.root_lo, TreeNode.root_hi, TreeNode.root_mid le_rfl]
  unfold cNeq; norm_num

theorem btLocalCatch_root_d1_ne_zero :
    btLocalCatch cNeq (fun i => if i = 0 then 0 else if i = 1 then 1 / 2 else 1)
      (TreeNode.root 1) ≠ 0 := by
  rw [btLocalCatch_root_d1]; norm_num

theorem btExpectedCatch_d1_ge :
    1 / 84 ≤ btExpectedCatch cNeq 1 (fun i => if i = 0 then 0 else if i = 1 then 1 / 2 else 1) :=
  backtracking_universal_disagreement_recovery le_rfl isProverVec_d1_valid

theorem btExpectedCatch_d1_ne_zero :
    btExpectedCatch cNeq 1 (fun i => if i = 0 then 0 else if i = 1 then 1 / 2 else 1) ≠ 0 := by
  have := btExpectedCatch_d1_ge; linarith

theorem btStepQueries_internal_pass :
    btStepQueries (TreeNode.root 1) true = 15 := by
  unfold btStepQueries; simp [TreeNode.root]

theorem btStepQueries_internal_fail_ne_15 :
    btStepQueries (TreeNode.root 1) false ≠ 15 := by
  unfold btStepQueries; simp [TreeNode.root]

/-! ### 8. Hypothesis-satisfiability witnesses for all binder-bearing compared theorems -/

theorem majProb_le_choose_mul_pow_nonvacuous :
    ∃ (r : ℕ) (_ : 1 ≤ r) (q : ℝ) (_ : 0 ≤ q) (_ : q ≤ 1), True :=
  ⟨2, by omega, 3 / 8, by norm_num, by norm_num, trivial⟩

theorem evalBS_radon_lower_bound_nonvacuous :
    ∃ (r d : ℕ) (_ : 1 ≤ r) (_ : 1 ≤ d) (a b : ℝ)
      (_ : 0 ≤ a) (_ : a < 1) (_ : 0 < b) (_ : b ≤ 1)
      (p : ℕ → ℝ) (_ : IsProverVec (2 ^ d) a b p), True :=
  ⟨1, 1, le_rfl, le_rfl, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    _, isProverVec_d1_valid, trivial⟩

theorem rightSpine_upper_bound_nonvacuous :
    ∃ (r d : ℕ) (_ : 1 ≤ r) (_ : 1 ≤ d), True :=
  ⟨2, 3, by omega, by omega, trivial⟩

theorem arbitrary_schedule_query_lower_bound_nonvacuous :
    ∃ (d m : ℕ) (_ : 2 ≤ d) (c Q : ℝ) (_ : 0 < c) (_ : c ≤ 1 / 2) (_ : 0 < Q)
      (w : Fin m → ℝ) (_ : IsFiniteDist w)
      (rSched : Fin m → ℕ → ℕ) (_ : ∀ i : Fin m, ∀ j < d, 1 ≤ rSched i j)
      (_ : ∀ i : Fin m, (∑ j ∈ Finset.range d, ((2 * rSched i j - 1 : ℕ) : ℝ)) ≤ Q)
      (_ : ∀ p : ℕ → ℝ, IsProverVec (2 ^ d) 0 1 p →
        c ≤ ∑ i : Fin m, w i * evalBSSched cNeq (rSched i) d 0 0 p), True := by
  refine ⟨2, 1, le_rfl, 1 / 3, 2, by norm_num, by norm_num, by norm_num,
    fun _ => 1, ⟨fun _ => by norm_num, by simp⟩,
    fun _ _ => 1, fun _ _ _ => le_rfl,
    fun _ => by simp,
    fun p hp => ?_, trivial⟩
  simp only [Fin.sum_univ_one, one_mul]
  rw [← evalBS_eq_evalBSSched cNeq 1 2 0 0 p]
  have hge := (evalBS_cNeq_one_two_ge_three_sevenths hp).1
  linarith

theorem loglog_schedule_achieves_const_nonvacuous :
    ∃ (d : ℕ) (_ : 1 ≤ d), True :=
  ⟨4, by omega, trivial⟩

theorem threshold_binary_search_eq_quarter_nonvacuous :
    ∃ (d : ℕ) (_ : 2 ≤ d), True :=
  ⟨2, le_rfl, trivial⟩

theorem leaky_isolation_lower_bound_nonvacuous :
    ∃ (N M : ℕ) (_ : 1 ≤ N) (_ : 1 ≤ M)
      (sys : TransitionSystem N) (_ : LeakyStrategy sys M), True :=
  ⟨2, 1, by omega, le_rfl, binChainSys 2, sampleLeakyStrat, trivial⟩

theorem leaky_isolation_tightness_nonvacuous :
    ∃ (N M : ℕ) (_ : 1 ≤ N) (_ : 1 ≤ M)
      (sys : TransitionSystem N) (y : ∀ t : Fin (N + 1), sys.Alphabet t)
      (_ : ∀ t, y t ≠ sys.trueState t)
      (_ : ∀ t : Fin N, sys.step t (y t.castSucc) = y t.succ), True :=
  ⟨2, 1, by omega, le_rfl, binChainSys 2, fun _ => true,
    fun _ => by simp [binChainSys], fun _ => rfl, trivial⟩

theorem backtracking_query_budget_nonvacuous :
    ∃ (d τ : ℕ) (_ : 1 ≤ d) (_ : τ < 5 * d)
      (_ : Fin τ → TreeNode d) (_ : Fin τ → Bool), True :=
  ⟨1, 4, le_rfl, by omega, fun _ => TreeNode.root 1, fun _ => true, trivial⟩

theorem backtracking_universal_disagreement_recovery_nonvacuous :
    ∃ (d : ℕ) (_ : 1 ≤ d) (p : ℕ → ℝ) (_ : IsProverVec (2 ^ d) 0 1 p), True :=
  ⟨1, le_rfl, _, isProverVec_d1_valid, trivial⟩

theorem backtracking_monotone_directed_recovery_nonvacuous :
    ∃ (d : ℕ) (_ : 1 ≤ d) (p : ℕ → ℝ) (_ : IsProverVec (2 ^ d) 0 1 p)
      (_ : ∀ i j, i ≤ j → j ≤ 2 ^ d → p i ≤ p j), True := by
  refine ⟨1, le_rfl, _, isProverVec_d1_valid, fun i j hij hj2 => ?_, trivial⟩
  have hj2' : j ≤ 2 := by simpa using hj2
  have hi2 : i ≤ 2 := le_trans hij hj2'
  interval_cases i <;> interval_cases j <;> first | omega | norm_num

end CrossExamDebateCollapse.Sanity
