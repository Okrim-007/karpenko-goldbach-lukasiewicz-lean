import Mathlib
import LPT.ParityWalsh

/-!
# The bridge ℕ ↔ Boolean cube (note 3, Theorem "Walsh parity identity")

`enc s = ∑_{i ∈ s} 2^i` identifies `Finset (Fin n)` with `{0, …, 2ⁿ - 1}` (binary digits), and
complementation becomes `x ↦ (2ⁿ - 1) - x` (`enc_compl`).  Hence for every `g : ℕ → ℝ`

  `∑_{x < 2ⁿ} g x · g (2ⁿ - 1 - x) = ∑_s g(enc s) · g(enc sᶜ)`   (`sum_reflect_eq_cube`)

and, with `λ₀(0) = 0`, `C(2ⁿ - 1) = 2ⁿ ∑_S (-1)^{|S|} λ̂(S)²` (`goldbach_liouville_walsh`).
-/

namespace CubeBridge
open Finset ArithmeticFunction

variable {n : ℕ}

/-- Binary encoding of a subset of `Fin n`. -/
def enc (s : Finset (Fin n)) : ℕ := ∑ i ∈ s, 2 ^ (i : ℕ)

lemma enc_univ : enc (univ : Finset (Fin n)) = 2 ^ n - 1 := by
  unfold enc
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) n, Nat.geomSum_eq le_rfl]
  simp

lemma enc_add_compl (s : Finset (Fin n)) : enc s + enc (univ \ s) = 2 ^ n - 1 := by
  rw [← enc_univ]
  unfold enc
  rw [add_comm, Finset.sum_sdiff (subset_univ s)]

lemma enc_compl (s : Finset (Fin n)) : enc (univ \ s) = 2 ^ n - 1 - enc s := by
  have := enc_add_compl s; omega

lemma enc_lt (s : Finset (Fin n)) : enc s < 2 ^ n := by
  have := enc_add_compl s
  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

lemma enc_injective : Function.Injective (enc : Finset (Fin n) → ℕ) := by
  intro s t h
  have h' : (∑ k ∈ s.map Fin.valEmbedding, 2 ^ k) = ∑ k ∈ t.map Fin.valEmbedding, 2 ^ k := by
    simpa [enc] using h
  have := Finset.geomSum_injective (le_refl 2) h'
  exact Finset.map_injective Fin.valEmbedding this

lemma image_enc : (univ : Finset (Finset (Fin n))).image enc = range (2 ^ n) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (enc_lt s)
  · rw [Finset.card_image_of_injective _ enc_injective, Finset.card_range, Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]

/-- **The bridge**: Goldbach-type reflection on `{0,…,2ⁿ-1}` is complementation on the cube. -/
theorem sum_reflect_eq_cube (g : ℕ → ℝ) :
    ∑ x ∈ range (2 ^ n), g x * g (2 ^ n - 1 - x) =
      ∑ s : Finset (Fin n), g (enc s) * g (enc (univ \ s)) := by
  rw [← image_enc, Finset.sum_image (fun s _ t _ h => enc_injective h)]
  apply Finset.sum_congr rfl
  intro s _
  rw [enc_compl]

/-- Liouville with `λ₀(0) = 0`. -/
noncomputable def lam0 (x : ℕ) : ℝ := if x = 0 then 0 else LiarSieve.lam x

/-- The parity-sensitive Goldbach correlation `C(N) = ∑_{0<x<N} λ(x) λ(N-x)`. -/
noncomputable def C (N : ℕ) : ℝ := ∑ x ∈ Ioo 0 N, LiarSieve.lam x * LiarSieve.lam (N - x)

lemma C_eq_range (N : ℕ) :
    C N = ∑ x ∈ range (N + 1), lam0 x * lam0 (N - x) := by
  unfold C
  have : ∀ x ∈ range (N + 1), lam0 x * lam0 (N - x) =
      if x ∈ Ioo 0 N then LiarSieve.lam x * LiarSieve.lam (N - x) else 0 := by
    intro x hx
    simp only [Finset.mem_range] at hx
    simp only [lam0, Finset.mem_Ioo]
    by_cases h0 : x = 0
    · simp [h0]
    · by_cases hN : x = N
      · simp [hN]
      · have hx0 : 0 < x := by omega
        have hxN : x < N := by omega
        have hNx : N - x ≠ 0 := by omega
        simp [h0, hNx, hx0, hxN]
  rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
  omega

/-- **`C(2ⁿ - 1) = 2ⁿ ∑_S (-1)^{|S|} λ̂(S)²`** (λ read on binary digits, `λ₀(0) = 0`). -/
theorem goldbach_liouville_walsh :
    C (2 ^ n - 1) = 2 ^ n * ∑ S : Finset (Fin n),
      (ParityWalsh.hat (fun s => lam0 (enc s)) S) ^ 2 * (-1) ^ S.card := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [C_eq_range, Nat.sub_add_cancel h1, sum_reflect_eq_cube (fun x => lam0 x),
    ← ParityWalsh.walsh_complement]

end CubeBridge
