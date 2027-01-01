# Exact collapse, non-monotonicity, leaky isolation, and backtracking recovery in cross-examination debate (Lean 4)

> Generated and machine-checked by AI systems. No human mathematician has yet refereed the proof.

Standalone pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of exact `Theta_r((log N)^(-1/r))` collapse for non-backtracking `(2r-1)`-bit midpoint-majority binary search against stateless randomized provers, the `Omega(log N log log N)` query lower bound for `d >= 2` over finite mixtures of nonadaptive depth-indexed odd-majority schedules with common per-schedule budget `Q > 0` (matched in order for target `1/32`), failure of monotone improvement at depth two (`1/4 < V_2^(2r-1,->)` proved over all admissible vectors for each fixed `r >= 2`, while one witness gives `<= 1361/4096 < 1/3 = V_2^(1,->)`) and `d = 4` witness reversal (`<= 32657/131072 < 1/4`), the exact `max(1/N, 1/(2M))` conditional-product leaky-isolation minimax theorem on finite-alphabet deterministic transition systems (tight given a disjoint step-consistent trajectory, versus `1/N` judge-first), and `O(log N)` endpoint-verified three-slot five-sample backtracking recovery — guaranteeing universal disagreement catch `>= 1/84` without monotonicity or margin assumptions, and directed catch `>= 1/112` under monotonicity (with an existential non-monotone family whose directed catch tends to `0`) — across 15 compared statements (13 main results + 2 supporting statements).

Companion write-up and archive: <https://mathdiscoveries.org/results/cross-exam-debate-collapse>.

## Compared Statements (15 of 15 Exact: 13 Main Results + 2 Supporting Statements)

All 15 statements listed in `comparator.json` are specified in `Challenge.lean` and proved in `CrossExamDebateCollapse` (re-exported by `Solution.lean`); the companion write-up groups entries 1 and 12 (`majProb_le_choose_mul_pow` and `backtracking_query_budget`) as supporting statements and the remaining 13 as main results. In `CrossExamDebateCollapse/fidelity.json` all 15 claim entries have `counts_as_lean: true` and `fidelity: exact`; `is_main` is `true` for the 13 main results and `false` for the two supporting statements:

1. `CrossExamDebateCollapse.majProb_le_choose_mul_pow`
2. `CrossExamDebateCollapse.evalBS_radon_lower_bound`
3. `CrossExamDebateCollapse.exact_small_depth_values`
4. `CrossExamDebateCollapse.rightSpine_upper_bound`
5. `CrossExamDebateCollapse.arbitrary_schedule_query_lower_bound`
6. `CrossExamDebateCollapse.loglog_schedule_achieves_const`
7. `CrossExamDebateCollapse.threshold_binary_search_eq_quarter`
8. `CrossExamDebateCollapse.d2_uniform_nonmonotonicity_paradox`
9. `CrossExamDebateCollapse.d4_depth_reversal_witness`
10. `CrossExamDebateCollapse.leaky_isolation_lower_bound`
11. `CrossExamDebateCollapse.leaky_isolation_tightness`
12. `CrossExamDebateCollapse.backtracking_query_budget`
13. `CrossExamDebateCollapse.backtracking_universal_disagreement_recovery`
14. `CrossExamDebateCollapse.backtracking_monotone_directed_recovery`
15. `CrossExamDebateCollapse.backtracking_nonmonotone_directed_counterexample`

## Verification Surface

- `Challenge.lean`: Frozen specification containing all 27 explicit core definitions/structures and all 15 compared theorem statements. The 28 `domain_model_checks` in `CrossExamDebateCollapse/fidelity.json` cover these 27 and the derived equality procedure `instDecidableEqTreeNode.decEq`. `Challenge.lean` also declares 3 explicit instances, `TransitionSystem.instFintypeAlphabet`, `TransitionSystem.instDecidableEqAlphabet` and `TreeNode.instFintype`, which have no entry of their own among those 28.
- `Solution.lean`: Re-exports `CrossExamDebateCollapse` without introducing additional axioms or `sorry`.
- `comparator.json`: Lists all 15 compared theorems under permitted axioms `propext`, `Classical.choice`, and `Quot.sound` (`0 sorry` outside `Challenge.lean`, `0 native_decide`).
- `CrossExamDebateCollapse/Sanity.lean`: 65 named theorems: 28 affirmative and 26 negative definition checks across the specification surface, plus 11 hypothesis-satisfiability witnesses covering all 11 binder-bearing compared theorems (the remaining 4 theorems are closed propositions).
- `CrossExamDebateCollapse/Verify.lean` and `CrossExamDebateCollapse/axioms.out`: `#print axioms` reports for the 149 explicitly listed proof-library declarations (15 compared + 134 supporting; `Sanity.lean` is checked separately).
- `CrossExamDebateCollapse/receipt.json` and `CrossExamDebateCollapse/fidelity.json`: Kernel verification receipt and recorded statement-fidelity assessment (`15 of 15` compared declarations exact, each with `counts_as_lean: true`; `is_main` is `true` for the 13 main results and `false` for `majProb_le_choose_mul_pow` and `backtracking_query_budget`; `28 of 28` audited domain-model entries exact across the 27 explicit core definitions plus derived `instDecidableEqTreeNode.decEq`, and all `37` static/kernel specification checks verified safe).

## Build and Comparator Replay

```sh
lake build CrossExamDebateCollapse Challenge Solution CrossExamDebateCollapse.Sanity
lake env lean CrossExamDebateCollapse/Verify.lean
```

To verify `Challenge.lean` against `Solution.lean` via `comparator.json`, run the Lean `comparator` tool on `comparator.json` after building `Challenge` and `Solution`.

## Prior Work

Key motivating and related works logged in the literature search:

- G. Irving, P. Christiano, and D. Amodei, *AI safety via debate* (2018), `arXiv:1805.00899`.
- J. Brown-Cohen, G. Irving, and G. Piliouras, *Scalable AI Safety via Doubly-Efficient Debate* (2023; ICML 2024), `arXiv:2311.14125`.
- J. Brown-Cohen, G. Irving, G. Piliouras, L. Chen, J. Li, and Z. Xun, *Avoiding Obfuscation with Prover-Estimator Debate* (2025), `arXiv:2506.13609`.
- J. Brown-Cohen, G. Irving, S. C. Marshall, I. Newman, G. Piliouras, and M. Szegedy, *Debate is efficient with your time* (2026), `arXiv:2602.08630`.
- B. Barnes and P. Christiano, *Writeup: Progress on AI Safety via Debate*, AI Alignment Forum (February 2020), `https://www.alignmentforum.org/posts/Br4xDbYu4Frwrb64a/writeup-progress-on-ai-safety-via-debate-1`.
- U. Feige, P. Raghavan, D. Peleg, and E. Upfal, *Computing with noisy information*, SIAM J. Comput. 23(5) (1994), 1001-1018, `doi:10.1137/S0097539791195877`.
- A. Pelc, *Searching games with errors -- fifty years of coping with liars*, Theor. Comput. Sci. 270(1-2) (2002), 71-109, `doi:10.1016/S0304-3975(01)00303-6`.
- R. M. Karp and R. Kleinberg, *Noisy binary search and its applications*, Proc. SODA (2007), 881-890, `Zbl 1302.68107`.
- M. Ben-Or and A. Hassidim, *The Bayesian learner is optimal for noisy binary search (and pretty good for quantum as well)*, Proc. FOCS (2008), 221-230, `doi:10.1109/FOCS.2008.58`.
- Y. Gu and Y. Xu, *Optimal bounds for noisy sorting*, Proc. STOC (2023), `doi:10.1145/3564246.3585131`, `arXiv:2302.12440`.
- L. Gretta and E. Price, *Sharp noisy binary search with monotonic probabilities*, LIPIcs ICALP 2024, Article 75, `doi:10.4230/LIPIcs.ICALP.2024.75`.
- D. Dereniowski, A. Łukasiewicz, and P. Uznański, *Noisy (binary) searching: simple, fast and correct*, LIPIcs STACS 2025, Article 29, `doi:10.4230/LIPIcs.STACS.2025.29`.
- Robert D. Nowak, "The Geometry of Generalized Binary Search" ([arXiv:0910.4397](https://arxiv.org/abs/0910.4397)).
- Rayne Holland, Liming Zhu, Jason Xue, "When Honesty is Not Enough in AI Debate" ([arXiv:2609.29189](https://arxiv.org/abs/2609.29189)).
- Jiawei Li, Zhiyang Xun, Lijie Chen, Jonah Brown-Cohen, "How to Have a Sensitive Debate: An Instance-Optimal Protocol for AI Debate" ([arXiv:2610.02557](https://arxiv.org/abs/2610.02557)).
- Ziyi Guan, Yael Tauman Kalai, Ron Rothblum, Zoe Xi, "Efficient Scalable Oversight via Rewinding" ([arXiv:2610.40535](https://arxiv.org/abs/2610.40535)).

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
