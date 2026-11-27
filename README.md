# Tautologies, the liar, and powers of two in a Goldbach-type Łukasiewicz matrix: code and data

Mirko Čubrilo (University of Zagreb; University North, Varaždin, Croatia).

This repository accompanies the paper (`paper/cubrilo_karpenko_tlms.pdf`, submitted to the
*Transactions of the London Mathematical Society*). It contains the Lean 4 formalisation
(`lean/`), all scripts and their outputs (`numeric/`, `outputs/`, `colab/`), the ErgoAI
cross-check (`ergo/`), a map from every claim in the paper to its Lean declaration or script
(`CLAIMS.md`), and the change log from the independent audit (`CHANGELOG_v22.md`).

**Continuous integration** (`.github/workflows/lean.yml`) builds the Lean project from scratch
with the pinned toolchain and Mathlib revision. It then prints the axioms of all 72 audited
declarations and checks that they depend only on `propext`, `Classical.choice` and `Quot.sound`,
and that no `sorry` occurs.

The rest of this file is the audit package README (version 22).

---

# Audit package: Karpenko / Goldbach note, version 22

Self-contained sources for an independent **mathematical** and **Lean 4** audit of

> *Tautologies, the liar, and powers of two in a Goldbach-type Łukasiewicz matrix*,
> `paper/karpenko_note_v22.pdf` (15 pages, built 2026-11-24).

**New in v22 (response to audit R8):** all corrections C1–C4 and S1–S4 are made, and the
non-uniformity corollary suggested by the audit is added. Corollary 23 is generalised to all
filters with infinite members. The new Lean module is `lean/LPT/Uniform.lean`. Theorem
numbering is unchanged. See **`CHANGELOG_v22.md`** for every change with its v22 line numbers.
The v21 source is kept as `paper/karpenko_note_v21.tex`.

**An independent Lean build is the remaining step** that audit R8 could not perform:
`cd lean && lake exe cache get && lake build && lake env lean AuditAxioms.lean` should
reproduce `lean/audit_axioms.log` (72 lines).

**New in v21:** Theorem 4 decides the literal reading completely, and it is formalised in
`lean/LPT/Literal.lean`. The introduction is restructured, and Corollary 20 carries an
explicit caveat. See the top of `CLAIMS.md` for the full list of changes and line numbers.

Main claims, from the abstract:

1. Under the **literal** reading of Karpenko's §VII.5 the matrix has a tautology **iff `n` is
   even or `Ω(n) ≤ 2`** (`Literal.lit_taut_iff`). So it detects a multiplicative property of
   `n`, not Goldbach pairs, and the "easy necessity" already fails at `n = 3`.
2. Under the **natural** reading, `M^G_{n+1}` has a tautology **iff `n` is a power of 2**
   (`Karpenko.tautology_iff_pow_two`).
3. **Main result: exact criterion for an arbitrary predicate `P`.** A tautology exists iff `P`
   marks an antidiagonal pair at every level of multiples `2^v e`. Equivalently, there is one
   local condition for each prime divisor of `n` (`Barrier.taut_iff_marked`,
   `Barrier.taut_iff_local`). Claim 2 and Karpenko's Theorem 4 are special cases.
4. **Satisfiability is not blind.** For even `n ≥ 8`, one formula `τ` is satisfiable in the
   `n`-th matrix iff `n` is a sum of two distinct primes (`Barrier.goldbach_iff_tau_sat`). This
   yields a ladder of filters over reduced products. No reduced product over a filter whose
   members are all infinite has a tautology (`Barrier.goldbach_no_taut_reduced_inf`; depth bound
   `log₂ n − 2`).
5. **Clones.** The Goldbach matrix is quasiprimal iff `n = 2^k`. For `n = 2^k` it is
   term-equivalent to `M^∅` and to the Łukasiewicz chain.

The authors ask auditors to check (a) the mathematics of the PDF and (b) that the Lean
statements really say what the paper claims. The second point matters most for the
definitions `impG`, `impP`, `impL`, `taut`, `eval`, `τ` and the reduced-product semantics.

---

## Layout

| Path | Contents |
|---|---|
| `paper/karpenko_note_v22.pdf` | The note under audit |
| `paper/karpenko_note_v22.tex` | Its LaTeX source (v21 source kept as `karpenko_note_v21.tex`) (single file, `amsart`; compile with `pdflatex` twice) |
| `lean/` | Lean 4 + Mathlib project `LPT` (32 files in `lean/LPT/`) |
| `lean/AuditAxioms.lean` | `#print axioms` for **every** Lean name cited in the PDF, plus the `Literal` and `Uniform` declarations (72 in total) |
| `lean/audit_axioms.log` | Output of `AuditAxioms.lean` on the authors' machine |
| `lean/Axioms.lean`, `AxNew.lean`, `AxFlip.lean` | Older axiom checks (wider scope, see below) |
| `ergo/` | ErgoAI (Flora-2) cross-check models and their generators |
| `numeric/` | Python scripts behind the computational remarks in the PDF |
| `numeric/repro_*.py` | Clean re-implementations written for this package (periods `n ≤ 3000`, `2^k ≤ 2048` with no primes, the literal reading of Theorem 4) |
| `run_numeric.sh` | Re-runs every numerical check and writes its output to `outputs/` |
| `outputs/` | Outputs of `run_numeric.sh` and of the ErgoAI queries, as produced on the authors' machine |
| `colab/` | Long computation: ternary invariant relations, `n ≤ 14` (with its output; not re-run, takes hours) |
| `CLAIMS.md` | Map: result in the PDF → Lean declaration / file / script / output |
| `SHA256SUMS.txt` | Checksums of all files |

## Building the Lean part

Requirements: [elan](https://github.com/leanprover/elan) and git. Everything else is pinned.

* toolchain: `leanprover/lean4:v4.37.0-rc1` (`lean/lean-toolchain`)
* Mathlib: rev `5fc503cdd50c2c198f54ccc97121ec82919e2930` (`lean/lake-manifest.json`)

```sh
cd lean
lake exe cache get        # prebuilt Mathlib oleans (otherwise Mathlib builds from source, takes hours)
lake build                # builds the whole LPT library
lake env lean AuditAxioms.lean
```

Expected result (as in `audit_axioms.log`): every line reads
`'<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`
(`Barrier.evalProd_congr` depends on no axioms at all). No `sorryAx`, and no `axiom` declarations
in `LPT/`. To check this independently:

```sh
grep -nE '\bsorry\b|\badmit\b|^axiom|native_decide|implemented_by|extern' LPT/*.lean
```

On the authors' machine the only hit is a comment in `Basic.lean`.

The build prints harmless warnings of the form *"imports `Mathlib` … designed for use with the
module system"*.

### Scope of the Lean library

`LPT.lean` imports all 32 files. The files used by the note are:

`Karpenko, Periods, Barrier, OneGen, Local, Atom3, SubEq, Quasi, Reduce, Sep, SepG, Equiv,
LukEq, Trans, Split, GoldLuk, PTS, Disc4, Family, Jevons, Satisfy, Reduced, Depth, Literal, Uniform`.

`Literal.lean` uses two lemmas about `Ω` from `ModalDivisor.lean`: `cardFactors_div_prime` and
`cardFactors_lt_of_proper`. `ModalDivisor.lean` imports `LiarSieve.lean`. Those two lemmas need
checking; the rest of these two files does not.

The remaining files belong to other parts of the project and are **outside the scope of this
note**. They compile together with it and need not be audited: `Basic, Sundaram, ParityWalsh,
CubeBridge, LiarFlip`, and the parts of `LiarSieve, ModalDivisor` not used by `Literal.lean`.

### What is *not* formalised (stated in §"Formalisation and computation" of the PDF)

* The density theorem of van der Corput / Chudakov / Estermann. In the ultrafilter/Fréchet part
  of the ladder theorem it enters **only as a hypothesis** (`Barrier.sat_of_compl_mem`).
* The remark on embeddings `M_{n+1}(P) ↪ M_{m+1}(P)`. This is computational only
  (`numeric/embeddings.py`).
* The check of Karpenko's Theorem 5 formula for even `n ≤ 30` (`numeric/karpenko_even.py`).
* The analogies remark (Gauss lemma, torus-knot signatures).

## ErgoAI cross-check (`ergo/`)

Built with ErgoAI Reasoner 3.0 (<https://github.com/ErgoAI/ErgoEngine>).

* `karpenko.ergo` with `karpenko_queries.txt`: `impE`, `impG_lit` and `impG`; one-generated
  subalgebras and the value of `U` for `3 ≤ n ≤ 64`.
* `taut_terms.ergo` with `taut_queries.txt` (generated by `sync_taut.py` / `sync_noprime.py`):
  explicit tautologies for `n = 4, 8, 16`, also with no number regarded as prime.
* `certs16.ergo` with `check16.ergo` (generated by `gen_certs.py`): ternary certificates, `n = 16`.
* `fr_*.ergo` (generated by `gen_fractran_ergo.py`, which needs `numeric/fractran_goldbach.py`
  on the `PYTHONPATH`): the FRACTRAN remark.

Run a query file from inside `ergo/` with `runergo < karpenko_queries.txt` (on Windows:
`runergo.bat`). The outputs on the authors' machine are `outputs/ergo_*.txt`.

## Numerics (`numeric/`, `colab/`)

The scripts use plain Python 3 (standard library only). To re-run everything:

```sh
sh run_numeric.sh                  # or: PYTHON=/path/to/python sh run_numeric.sh
```

The individual scripts must be run from inside `numeric/`, because several of them import
`clone_equiv.py`, `finn_unary.py` or `repro_common.py` from the same directory. Some comments
and outputs of the older scripts are in Croatian. `CLAIMS.md` (part B) lists, for each sentence
of the PDF with a computational claim, the script that supports it and its output file.

All 11 outputs that support a number in the PDF ran to completion (`# exit code: 0`). The
supporting and exploratory scripts of the clone section grow without bound in `n`. They are
stopped after `LIMIT` seconds, and their outputs are marked `# STOPPED … (output above is
partial)`. No sentence of the PDF depends on them beyond what the completed part shows.

## Provenance

The computations, the Lean formalisation and the drafts were produced with the assistance of
Claude (Anthropic), as stated in the Acknowledgements of the PDF. The primary source
(A. S. Karpenko, *Łukasiewicz's Logics and Prime Numbers*, Luniver Press 2006) is not included
for copyright reasons. Auditors need §VI–VII of that book, in particular §VII.3 (matrix `M^e`,
Theorems 4–5) and §VII.5 (the Goldbach proposal).

**Fidelity to the source (audit item S5, closed for v22).** The authors compared the note with
the book: §VII.3 is on p. 107, and §VII.5 is on pp. 110–111.
* Definition 2 (`→e`, clauses (i)–(v), `~x = n − x`, designated `{n}`, `n ≥ 3`), Lemma 1ᵉ and the
  formula `U = ~((x→y)→~(x→y)) → (~(x→y)→(x→y))` agree verbatim with p. 107. The book prints
  "0 < x < y < n u x + y < n" in clause (i); the "u" is a misprint for "and".
* The literal reading transcribes p. 110: "The items (ii) and (iv) in the definition of x →e y
  must be restricted: x and y are not prime numbers. Otherwise x →e y = n. Let's denote the
  function so defined by x →G y." The v22 PDF now quotes this sentence in Definition 3.
  `Literal.impL` implements it: the value is `n` when `x` or `y` is prime, in clauses (ii) and
  (iv) only.
* The **natural reading is the authors' own**, and the note now says so explicitly. Karpenko
  states only the literal restriction and the remark that "the necessity condition is very easily
  proven" while sufficiency meets "serious difficulties" (p. 110). He refers there to "an analogue
  of Theorem 5 (sufficiency)", apparently meaning Theorem 4, whose part I is called
  "Sufficiency".
* Under the literal reading, clause (ii) concerns pairs of different parity with `x + y = n`.
  Such pairs exist only for odd `n`, so for even `n` the restriction changes only clause (iv).
  This is why the literal reading cannot see Goldbach pairs (Theorem 4 of the note).

## License

Code: Apache License 2.0 (`LICENSE`). Manuscript in `paper/`: CC BY 4.0. See `NOTICE`.
