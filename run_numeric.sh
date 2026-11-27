#!/bin/sh
# Re-run every numerical check of karpenko_note_v20 and store the outputs in outputs/.
# Usage:  sh run_numeric.sh            (PYTHON=python3 by default; override: PYTHON=py sh run_numeric.sh)
# Standard library only. The whole run takes roughly 10-30 minutes on a laptop.
PY="${PYTHON:-python3}"
ROOT="$(cd "$(dirname "$0")" && pwd)"
OUT="$ROOT/outputs"
mkdir -p "$OUT"
cd "$ROOT/numeric" || exit 1

run () {            # run <output-name> <script> [args...]
  name="$1"; shift
  echo ">>> $PY $*"
  start=$(date +%s)
  { echo "# command: python $*"; "$PY" -X utf8 "$@" 2>&1; echo "# exit code: $?"; } > "$OUT/$name.txt"
  echo "    done in $(( $(date +%s) - start )) s -> outputs/$name.txt"
}

# --- claims with a number in the PDF (see CLAIMS.md, part B) ---
run repro_literal_U      repro_literal_U.py 3 64          # tex 138-145, obs:literal
run repro_pow2_noprime   repro_pow2_noprime.py 2048 600   # tex 195-216
run sharpness_n34        sharpness.py 34 34               # tex 310-311 (all P, n <= 34)
run local_check          local_check.py                   # tex 339-340 (12 000 random P, n <= 60)
run finn_invariant       finn_invariant.py 3 4 5 6 7 8 9 10 11 12 15   # tex 367
run karpenko_even_n30    karpenko_even.py 31              # tex 492 (even n <= 30)
run disc_build_n4        disc_build.py 4                  # tex 501 (writes disc_n4.lean.txt)
run embeddings           embeddings.py                    # tex 619-620
run gorbatov_family_140  gorbatov_family.py 140           # tex 634-636
run jevons_type          jevons_type.py                   # tex 714
run repro_periods        repro_periods.py 3000            # tex 788

# --- supporting / exploratory computations for Section "clones" (no number quoted in the PDF) ---
# Several of them grow without bound in n; each is stopped after LIMIT seconds (default 180).
LIMIT="${LIMIT:-180}"
limited () {        # limited <output-name> <script> [args...]
  name="$1"; shift
  echo ">>> $PY $*   (limit $LIMIT s)"
  { echo "# command: python $*"; "$PY" -X utf8 run_limited.py "$LIMIT" "$@" 2>&1
    echo "# exit code: $?"; } > "$OUT/$name.txt"
}
for s in clone_equiv clone_equiv_k3 quasiprimal auto_onegen luk_equiv luk_search sep_family \
         disc_local disc_converse disc_witness disc_construct disc_bool disc_bool16 \
         vc_spectrum fractran_goldbach; do
  limited "$s" "$s.py"
done
limited disc_bool_empty_n16 disc_bool_empty.py 16
echo "All outputs in $OUT"
