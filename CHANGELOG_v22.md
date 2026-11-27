# Change log v21 → v22 (response to audit R8)

Source: `paper/karpenko_note_v22.tex`. The v21 source is kept as `paper/karpenko_note_v21.tex` for
diffing. Line numbers refer to v22.

**Theorem numbering is unchanged.** Every `\label` has the same number as in v21, which was
checked by comparing the `.aux` files. The non-uniformity result is an unnumbered corollary for
this reason. No existing Lean declaration was modified. The only Lean change is the new module
`lean/LPT/Uniform.lean`, with 6 new declarations. `lean/AuditAxioms.lean` now covers
72 declarations, and `lean/audit_axioms.log` is regenerated: all depend only on
`propext, Classical.choice, Quot.sound`, except `Barrier.evalProd_congr`, which depends on none.

| Audit item | Location in v22 | Change |
|---|---|---|
| C1 | abstract, l. 49–51 | "for even n ≥ 8, a single one-variable formula τ … iff n is a sum of two distinct primes" |
| C1 (products) | abstract l. 52–53; Thm 21 items (1), (2), l. 630–633 | "Goldbach with distinct primes" |
| C2 | §"Local and global", l. 798–801 | "τ is satisfiable iff D_n(P) contains a point x with 2x ≠ n"; the shortcut D_n(P) ≠ {n/2} is stated only for even n; for odd n, D_n(P) = ∅ |
| C3 + S1 | Cor 23, l. 674–688 | Restated for every filter whose members are all infinite (every filter extending the Fréchet filter, every non-principal ultrafilter). A proof is added, together with a note on Mathlib's order (`F ≤ cofinite` = F extends the Fréchet filter). Lean: `Barrier.no_taut_reduced_inf`, `Barrier.goldbach_no_taut_reduced_inf` (no parity or cofinite hypothesis). The old `no_taut_reduced` is unchanged and is a special case |
| S1 | abstract, l. 54–56 | "no reduced product over a filter whose members are all infinite (in particular over any non-principal ultrafilter) has any tautology" |
| C4 | Appendix A, l. 958–960 | Lemma 10 (one-generator reduction) and Lemma 11 (Euclid by subtraction) together give Thm 12 |
| S2 | abstract, l. 59–61 | "The main theorems are formalised …; finite computations … and the cited analytic density theorem are identified separately" |
| S3 | Appendix A "Method", l. 966–969 | "Each of the principal new theorems …"; notes that some observations are computational only and that some exploratory computations were stopped |
| S4 | §"Local and global" (FRACTRAN), l. 785–788 | "designed to halt iff …; tested on small cases and bounded runs, but the correctness of the compilation is not proved" |
| S5 | Definitions 2–3 and the paragraph after them | **Closed after the audit.** Compared with Karpenko pp. 107 and 110–111. Definition 2 now cites p. 107, and Definition 3 quotes Karpenko's sentence from p. 110 verbatim. The note states that the natural reading is the authors' own and records the misprint "u" in clause (i). Details in README, "Fidelity to the source". Numbering unchanged |
| Audit §7 (non-uniformity) | after Cor 23, l. 690–700 | New unnumbered corollary: every term of M^G_{2^k+1} representing Łukasiewicz implication has depth ≥ k − 2, so no uniform term exists. Lean: `Barrier.luk_term_depth`, `Barrier.no_uniform_luk_term`. Credited to the review |
| — | §"Formalisation and computation", l. 917–920 | Mentions `LPT/Uniform.lean` |
| — | Acknowledgements | Thanks to ChatGPT (OpenAI) for the independent audit of v21 (added after the audit was closed; no mathematical change) |
| — | preamble, l. 15 | `\newtheorem*{corollary*}` (unnumbered corollary) |

## New Lean declarations (`lean/LPT/Uniform.lean`)

* `Barrier.eval_odd_interior`: for odd n ≥ 3, the constant valuation 1 stays in (0, n), for every P.
* `Barrier.exists_val_finite`: if P marks no even pair, one valuation (1 at odd n, 2 at even n)
  gives the top value only at finitely many n.
* `Barrier.no_taut_reduced_inf`, `Barrier.goldbach_no_taut_reduced_inf`: no tautology in
  ∏ Mₙ(P)/F when every member of F is infinite.
* `Barrier.luk_term_depth`, `Barrier.no_uniform_luk_term`: non-uniformity.

## Not changed

All theorem statements of v21 and all existing Lean declarations are unchanged. No numerical
output was affected. The `outputs/` directory is identical to v21.

## TLMS copy (`paper/cubrilo_karpenko_tlms.tex`), 27 Nov 2026 — presentation only

* AI Declaration and Acknowledgements rewritten in the author's first person; ChatGPT model: GPT-6.2.
* Appendix A: every statement is assigned to one class — new (proved, Lean); known, proved here;
  cited; corrections to the source; computational only (with bounds); computational cross-checks;
  analogies. No mathematical change.
* Dependency diagram redrawn: Lemma 10 marked as known (Kalicki's test); added Lemma 11, Thm 5,
  Cor 13, Prop 14, Cor 20, Cor 23; Karpenko's Thm 5 removed from the diagram (only checked numerically);
  McNaughton removed from the cited results (not used).
* The remark "g^(2k)(x) → g^(2k)(x) is a tautology with no primes, checked for n ≤ 2048" now
  refers to Thm 9(1), which proves it for every predicate.
