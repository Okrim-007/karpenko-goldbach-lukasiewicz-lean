# Claims map: `karpenko_note_v22.pdf` → Lean / scripts

**v22:** theorem numbers are identical to v21, so the tables below are valid for v22 as they
stand. The line numbers in this file refer to the **v21** source, which is kept as
`paper/karpenko_note_v21.tex`. The v22 changes and their v22 line numbers are listed in
`CHANGELOG_v22.md`. `lean/AuditAxioms.lean` now covers 72 declarations.

Changes to this table for v22:
* Cor 23 `cor:noreduced` now refers to `Barrier.goldbach_no_taut_reduced_inf` and
  `Barrier.no_taut_reduced_inf` (file `Uniform`). These hold for every filter whose members
  are all infinite. The old `no_taut_reduced` (file `Depth`) remains as a special case.
* New unnumbered corollary (non-uniformity), after Cor 23: `Barrier.luk_term_depth`,
  `Barrier.no_uniform_luk_term` (file `Uniform`).
* C2: the condition used in the text is now that of the Lean theorem `Barrier.tau_sat_iff_D`
  (∃ x ∈ D_n(P), 2x ≠ n).

Unqualified names in the PDF live in the namespace shown here.

## What changed from v20 to v21

* **Theorem 4 (new, `thm:literal`)**: the literal reading of Karpenko's §VII.5 has a tautology
  iff `n` is even or `Ω(n) ≤ 2`. Statement at tex 166, proof in §4.1 (tex 407–436). Lean:
  `LPT/Literal.lean`, `Literal.lit_taut_iff`. In v20 this was an observation that left most odd
  `n` undecided.
* Introduction (tex 100–125): Theorem 12 is presented as the main result. A table contrasts
  validity and satisfiability.
* Corollary 20 (tex 600): added the explicit caveat that it is a reformulation of the
  conjecture.
* Abstract, §"Formalisation and computation" and Appendix A updated accordingly. The
  dependency diagram has a new node for Theorem 4.

## A. Formalised results

| PDF | tex line | Lean declaration(s) | File (`lean/LPT/`) |
|---|---|---|---|
| Thm 1 `thm:main` (tautology ⇔ `n = 2^k`) | 91 | `Karpenko.tautology_iff_pow_two` | Karpenko |
| **Thm 4 `thm:literal` (literal reading ⇔ `n` even or `Ω(n) ≤ 2`)** | 166, 407–436 | `Literal.lit_taut_iff`, `Literal.lit_no_taut`, `Literal.litTaut_iff_reaches`, `Literal.gen_gcd`, `Literal.gen_mul`; definition `Literal.impL` | Literal |
| Thm 5 `thm:obstruction` | 184, 209 | `Karpenko.no_tautology`, `Karpenko.no_tautology_of_odd_dvd` | Karpenko |
| Lemma 6 `lem:g` | 215 | `Karpenko.gv_zero, gv_n, gv_half, gv_small, gv_big` | Karpenko |
| Explicit tautology for `n = 2^k` | 228 | `Karpenko.tautology_pow_two` | Karpenko |
| Definition of `impG` (natural reading) | 896 | `Karpenko.impG` (**check that it transcribes Definition 3**) | Karpenko |
| Family `M_{n+1}(P)`, `P` = both prime | 265 | `Barrier.impP_prime` | Barrier |
| Thm 9 `thm:barrier` | 269–270 | `Barrier.tautP_pow_two`, `Barrier.no_tautP`, `Barrier.odd_pair_blind` | Barrier |
| Lemma 10 `lem:onegen` | 298 | `Barrier.taut_iff_reaches` | OneGen |
| Lemma 11 `lem:sub` | 311–321 | `Barrier.gen_gcd`, `Barrier.gen_mul` | OneGen |
| Thm 12 `thm:exact` (**main result**) | 324 | `Barrier.taut_iff_marked` | OneGen |
| Cor 13 `cor:local` | 351 | `Barrier.taut_iff_local` | Local |
| Goldbach points are units; atoms are free | 368–371 | `Barrier.goldbach_point_coprime`, `Barrier.goldbach_atom_free` | Local |
| Prop 14 `prop:atom3` | 378 | `Barrier.pres_atom3`, `Barrier.closed_pair_iff` | Atom3 |
| Thm 15 `thm:quasi` | 449–450 | `Barrier.not_quasi_of_no_taut`, `Barrier.quasi_empty_iff`, `Barrier.quasi_goldbach_iff` | Quasi, Sep, SepG |
| Thm 16 `thm:termeq` | 486–487 | `Barrier.goldbach_imp_term`, `Barrier.empty_imp_term`, `Barrier.empty_imp_luk_term`, `Barrier.luk_imp_empty_term`, `Barrier.goldbach_imp_luk_term` | Equiv, SepG, LukEq, Trans |
| Booleanizer / transfer evaluation | 512 | `Barrier.eval_tr` | Trans |
| Thm 17 `thm:factor` | 515 | `Barrier.goldbach_imp_luk_all`, `Barrier.luk_term_goldbach_iff` | GoldLuk, Split |
| Pigeonhole, no small points | 539 | `Barrier.luk_no_small_pts` | PTS |
| 514-node discriminator, `n = 4` | 564 | `Barrier.isDisc_four` | Disc4 |
| Thm 19 `thm:tau` | 581 | `Barrier.tau_iff_pair` | Satisfy |
| Cor 20 `cor:tau` | 594 | `Barrier.goldbach_iff_tau_sat` | Satisfy |
| Reduced products, Łoś for `γ` | 611–616 | `Barrier.evalProd_congr`, `Barrier.los_tau` | Reduced |
| Thm 21 `thm:ladder` | 623–624 | `Barrier.goldbach_iff_product`, `Barrier.finite_iff_cofinite`, `Barrier.ultra_iff`, `Barrier.exists_negative_iff` | Reduced |
| Density step (theorem as a **hypothesis**) | 647 | `Barrier.sat_of_compl_mem` | Reduced |
| Thm 22 `thm:depth` | 652, 661 | `Barrier.taut_depth_lower`, `Barrier.eval_band` | Depth |
| Cor 23 `cor:noreduced` | 671 | `Barrier.no_taut_reduced`, `Barrier.goldbach_no_taut_reduced` | Depth |
| Conflicts between tables | 697–698 | `Barrier.conflict_iff`, `Barrier.impE_scale_gen` | Family |
| `τ` satisfiable ⇔ `D_n(P) ≠ {n/2}`; unit invariance | 775–779 | `Barrier.tau_sat_iff_D`, `Barrier.taut_unit_invariant`, `Barrier.sat_unit_invariant` | Local, Jevons |
| Thm 25 `thm:odd` | 815, 875 | `Karpenko.revision_reduces_to_odd_part`, `Karpenko.gv_scale` | Karpenko |
| Prop 26 `prop:periods` | 831 | `Karpenko.small_periodic`, `Karpenko.period_formula` | Periods |

Also in `AuditAxioms.lean`: `Barrier.sub_goldbach_eq`, `Barrier.tau_sat_iff`.

**Points that most need human review.** Formal proofs certify the Lean statements only.
Please compare, in particular:

* `Karpenko.impG`, `Barrier.impP` **and `Literal.impL`** against Definitions 2–3 (tex 132–159)
  and Karpenko's §VII.3/§VII.5. `Literal.impL` was compared value by value with the ErgoAI
  model and with `numeric/repro_common.impGlit` for all `n ≤ 120`. Its clause (ii) is the
  reading "in clause (ii) [pairs of different parity] the value is `n` if `x` or `y` is prime".
  Same-parity pairs fall to Łukasiewicz's clause, exactly as in `→e`.
* `cardFactors` in `Literal.lit_taut_iff` is Mathlib's `ArithmeticFunction.cardFactors` = `Ω`.
* The tautology predicate, `τ`, the notion "sum of two distinct primes", the filters and the
  density hypothesis, and the clone notions (as listed for v20).

## B. Computational remarks (not formalised)

| tex line | Claim | Source → output |
|---|---|---|
| 177–179 | `U` is a tautology of the literal matrix for every even `n ≤ 64` and `n = 3`, and for no other odd `n ≤ 64` | `numeric/repro_literal_U.py` → `outputs/repro_literal_U.txt`; ErgoAI `ergo/karpenko.ergo` → `outputs/ergo_karpenko_queries.txt` |
| 166 (Thm 4, check) | Theorem 4 for `3 ≤ n ≤ 64` by the exact criterion | same two outputs (the "exact criterion" lines) |
| 248 | `g^(2k)(x) → g^(2k)(x)` also a tautology with no primes, `n = 2^k ≤ 2048` | `numeric/repro_pow2_noprime.py` → `outputs/repro_pow2_noprime.txt`; terms for `n = 4, 8, 16`: `ergo/taut_terms.ergo` → `outputs/ergo_taut_queries.txt` |
| 343–344 | Thm 12 over all `P`, `n ≤ 34` (~1.3·10⁵ cases) | `numeric/sharpness.py 34 34` → `outputs/sharpness_n34.txt` |
| 372–373 | Cor 13 vs. direct closure, 12 000 random `P`, `n ≤ 60` | `numeric/local_check.py` → `outputs/local_check.txt` |
| 400–401 | No other binary invariant, `n ≤ 12`, `n = 15` | `numeric/finn_invariant.py` → `outputs/finn_invariant.txt` |
| 401–402 | Ternary relations, `n ≤ 14` | `colab/invarijante_colab.py`, `colab/rezultat_10_14.txt` (not re-run: hours) |
| 555 | Karpenko's Thm 5 formula, even `n ≤ 30` | `numeric/karpenko_even.py 31` → `outputs/karpenko_even_n30.txt` |
| 564 | Construction of the 514-node discriminator | `numeric/disc_build.py 4` → `outputs/disc_build_n4.txt`, regenerates `numeric/disc_n4.lean.txt` identically |
| 685–686 | Embeddings, `8 ≤ n < m ≤ 120`, `n ≤ 40` | `numeric/embeddings.py` → `outputs/embeddings.txt` |
| 699–701 | Chromatic number `⌊log₂(N/8)⌋+1`, `N ≤ 140` (`= 5` at `N = 140`) | `numeric/gorbatov_family.py 140` → `outputs/gorbatov_family_140.txt` |
| 717 | `n = 16`: no ternary invariant avoids the diagonal, 17³ triples | `ergo/certs16.ergo`, `ergo/check16.ergo` → `outputs/ergo_check16_queries.txt` |
| 761 | FRACTRAN / register-machine remark | `numeric/fractran_goldbach.py` → `outputs/fractran_goldbach.txt`; `ergo/fr_*.ergo` |
| 779 | Unit invariance (type of `D_n`) | `numeric/jevons_type.py` → `outputs/jevons_type.txt` |
| 853–856 | Period formula vs. all cycles, `3 ≤ n ≤ 3000`, both matrices; examples `m = 3, 5, 7, 9, 15` | `numeric/repro_periods.py` → `outputs/repro_periods.txt` |

All rows above ran to completion (`# exit code: 0`). The outputs of the supporting scripts for
the clone section are stopped after 180 s and marked as partial (see `README.md`).
