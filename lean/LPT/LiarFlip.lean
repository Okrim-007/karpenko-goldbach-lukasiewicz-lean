import Mathlib

/-!
# The Liar with slope `β`: a flip bifurcation at the Łukasiewicz Liar; revision = tent map

`F β x = clamp(1/2 + β (1/2 - x))` on `[0,1]`.

* `flip_contract`: `|F β x - 1/2| ≤ β |x - 1/2|` (for `β ≥ 0`), hence for `β < 1` every orbit
  converges to `1/2` (`flip_tendsto_half`).
* `flip_one`: `F 1 x = 1 - x` (the Łukasiewicz Liar): every point has period at most `2`.
* `flip_two_cycle`: for `β ≥ 1`, `{0, 1}` is a 2-cycle (the classical Liar).
* `flip_linear`: inside the unclamped region `F β x - 1/2 = -β (x - 1/2)`.
* `revision_skip_tent`: Karpenko's revision `g y = 2y` (`2y < m`), `m - y` (otherwise), with the
  reflection step skipped, is the tent map `min (2y) (2m - 2y)`.
-/

namespace LiarFlip

noncomputable def F (β x : ℝ) : ℝ := max 0 (min 1 (1 / 2 + β * (1 / 2 - x)))

lemma abs_clamp_sub_half (y : ℝ) : |max 0 (min 1 y) - 1 / 2| ≤ |y - 1 / 2| := by
  rcases le_total y 0 with h | h
  · have : max 0 (min 1 y) = 0 := by
      rw [min_eq_right (by linarith)]; exact max_eq_left h
    rw [this, abs_of_neg (by norm_num : (0:ℝ) - 1/2 < 0), abs_of_neg (by linarith)]; linarith
  · rcases le_total y 1 with h1 | h1
    · rw [min_eq_right h1, max_eq_right h]
    · have : max 0 (min 1 y) = 1 := by rw [min_eq_left h1]; norm_num
      rw [this, abs_of_pos (by norm_num : (1:ℝ) - 1/2 > 0), abs_of_pos (by linarith)]; linarith

theorem flip_contract (β x : ℝ) (hβ : 0 ≤ β) : |F β x - 1 / 2| ≤ β * |x - 1 / 2| := by
  unfold F
  calc |max 0 (min 1 (1 / 2 + β * (1 / 2 - x))) - 1 / 2|
      ≤ |1 / 2 + β * (1 / 2 - x) - 1 / 2| := abs_clamp_sub_half _
    _ = β * |x - 1 / 2| := by
        rw [show 1 / 2 + β * (1 / 2 - x) - 1 / 2 = -(β * (x - 1 / 2)) by ring, abs_neg,
          abs_mul, abs_of_nonneg hβ]

theorem flip_iterate_bound (β x : ℝ) (hβ : 0 ≤ β) (k : ℕ) :
    |(F β)^[k] x - 1 / 2| ≤ β ^ k * |x - 1 / 2| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    calc |F β ((F β)^[k] x) - 1 / 2| ≤ β * |(F β)^[k] x - 1 / 2| := flip_contract _ _ hβ
      _ ≤ β * (β ^ k * |x - 1 / 2|) := mul_le_mul_of_nonneg_left ih hβ
      _ = β ^ k * β * |x - 1 / 2| := by ring

/-- **Sub-critical phase**: for `0 ≤ β < 1` every orbit converges to `1/2`. -/
theorem flip_tendsto_half (β x : ℝ) (hβ : 0 ≤ β) (h1 : β < 1) :
    Filter.Tendsto (fun k => (F β)^[k] x) Filter.atTop (nhds (1 / 2)) := by
  have hg : Filter.Tendsto (fun k : ℕ => β ^ k * |x - 1 / 2|) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ h1).mul_const |x - 1 / 2|
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => by
    rw [Real.norm_eq_abs]; exact flip_iterate_bound β x hβ k) hg

/-- **Critical point**: at `β = 1` the map is the Łukasiewicz Liar `x ↦ 1 - x` on `[0,1]`. -/
theorem flip_one (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : F 1 x = 1 - x := by
  unfold F
  rw [show 1 / 2 + 1 * (1 / 2 - x) = 1 - x by ring, min_eq_right (by linarith),
    max_eq_right (by linarith)]

theorem flip_one_period_two (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : F 1 (F 1 x) = x := by
  rw [flip_one x h0 h1, flip_one (1 - x) (by linarith) (by linarith)]; ring

/-- **Super-critical phase**: for `β ≥ 1`, `{0,1}` is a 2-cycle (the classical Liar). -/
theorem flip_two_cycle (β : ℝ) (hβ : 1 ≤ β) : F β 0 = 1 ∧ F β 1 = 0 := by
  unfold F
  constructor
  · rw [min_eq_left (by nlinarith)]; norm_num
  · rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)]

/-- In the unclamped region the deviation from `1/2` is multiplied by `-β`. -/
theorem flip_linear (β x : ℝ) (h : 0 ≤ 1 / 2 + β * (1 / 2 - x)) (h' : 1 / 2 + β * (1 / 2 - x) ≤ 1) :
    F β x - 1 / 2 = -β * (x - 1 / 2) := by
  unfold F
  rw [min_eq_right h', max_eq_right h]; ring

/-! ## Karpenko's revision is the tent map -/

/-- Karpenko's revision map on `{0,…,m}` (odd part `m`; no marked pairs). -/
def g (m y : ℕ) : ℕ := if 2 * y < m then 2 * y else m - y

/-- The tent map. -/
def tent (m y : ℕ) : ℕ := min (2 * y) (2 * m - 2 * y)

/-- Skipping the reflection step, the revision is the tent map (for `y ≤ m`, `m` odd). -/
theorem revision_skip_tent (m y : ℕ) (hm : m % 2 = 1) (hy : y ≤ m) :
    (if 2 * y < m then g m y else g m (g m y)) = tent m y := by
  unfold g tent
  by_cases h : 2 * y < m
  · simp only [h, ite_true]; omega
  · simp only [h, ite_false]
    have h2 : 2 * (m - y) < m := by omega
    simp only [h2, ite_true]; omega

end LiarFlip
