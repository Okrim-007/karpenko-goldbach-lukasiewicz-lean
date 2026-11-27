import LPT.Basic

/-!
# The sieve of Sundaram (1934)

Cross out every h = i + j + 2ij with 1 ≤ i ≤ j.  For h ≥ 1, h survives iff 2h+1 is prime.

Connection to the text: Ψ₄(K, x) = K(2x+1) + x = K + x + 2Kx, so the mathemes of
Mos's odd function Ψ₄ are exactly the numbers crossed out by Sundaram's sieve
(`matheme_iff_sundaram`).  The "linear periodization" of §8 is Sundaram's sieve.
-/

namespace LPT

/-- h is crossed out by Sundaram's sieve. -/
def SundaramExcluded (h : ℕ) : Prop := ∃ i j, 1 ≤ i ∧ i ≤ j ∧ i + j + 2 * i * j = h

theorem psi4_eq_sundaram (K x : ℕ) : psi4 K x = K + x + 2 * K * x := by
  unfold psi4; ring

/-- Mos's Ψ₄ *is* Sundaram's sieve. -/
theorem matheme_iff_sundaram (h : ℕ) : Matheme h ↔ SundaramExcluded h := by
  constructor
  · rintro ⟨K, x, hK, hx, rfl⟩
    rcases le_total K x with hle | hle
    · exact ⟨K, x, hK, hle, (psi4_eq_sundaram K x).symm⟩
    · exact ⟨x, K, hx, hle, by rw [psi4_eq_sundaram]; ring⟩
  · rintro ⟨i, j, hi, hij, rfl⟩
    exact ⟨i, j, hi, le_trans hi hij, psi4_eq_sundaram i j⟩

/-- **Correctness of Sundaram's sieve.** -/
theorem sundaram_correct {h : ℕ} (hh : 1 ≤ h) :
    ¬ SundaramExcluded h ↔ (2 * h + 1).Prime := by
  rw [← matheme_iff_sundaram]
  constructor
  · intro hm; exact ((diereme_iff h).mp ⟨hh, hm⟩).2
  · intro hp; exact not_matheme_of_prime hp

/-! ## The finite, executable sieve -/

/-- The numbers crossed out by Sundaram's sieve up to n: {i + j + 2ij | 1 ≤ i, j ≤ n}. -/
def crossed (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).image (fun ij => ij.1 + ij.2 + 2 * ij.1 * ij.2)

/-- Sundaram's sieve up to n: {2h+1 | 1 ≤ h ≤ n, h not crossed out}. -/
def sundaram (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n \ crossed n).image (fun h => 2 * h + 1)

/-- For h ≤ n, the bounded search used by `sundaram` is equivalent to `SundaramExcluded`. -/
lemma bounded_iff {n h : ℕ} (hn : h ≤ n) :
    (∃ i ∈ Finset.Icc 1 n, ∃ j ∈ Finset.Icc 1 n, i + j + 2 * i * j = h) ↔
      SundaramExcluded h := by
  constructor
  · rintro ⟨i, hi, j, hj, e⟩
    rw [Finset.mem_Icc] at hi hj
    rcases le_total i j with hle | hle
    · exact ⟨i, j, hi.1, hle, e⟩
    · exact ⟨j, i, hj.1, hle, by rw [← e]; ring⟩
  · rintro ⟨i, j, hi, hij, e⟩
    have hi' : i ≤ h := by
      rw [← e]; exact le_trans (Nat.le_add_right i j) (Nat.le_add_right _ _)
    have hj' : j ≤ h := by
      rw [← e]; exact le_trans (Nat.le_add_left j i) (Nat.le_add_right _ _)
    exact ⟨i, Finset.mem_Icc.mpr ⟨hi, by omega⟩, j,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩, e⟩

lemma mem_crossed {n h : ℕ} (hn : h ≤ n) : h ∈ crossed n ↔ SundaramExcluded h := by
  unfold crossed
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, hij, e⟩
    have hm := Finset.mem_product.mp hij
    exact (bounded_iff hn).mp ⟨i, hm.1, j, hm.2, e⟩
  · intro H
    obtain ⟨i, hi, j, hj, e⟩ := (bounded_iff hn).mpr H
    exact ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, e⟩

/-- **The finite sieve outputs exactly the odd primes ≤ 2n+1.** -/
theorem mem_sundaram {n p : ℕ} : p ∈ sundaram n ↔ p.Prime ∧ p ≠ 2 ∧ p ≤ 2 * n + 1 := by
  unfold sundaram
  rw [Finset.mem_image]
  constructor
  · rintro ⟨h, hmem, rfl⟩
    rw [Finset.mem_sdiff, Finset.mem_Icc] at hmem
    obtain ⟨⟨h1, hn⟩, hne⟩ := hmem
    rw [mem_crossed hn, sundaram_correct h1] at hne
    exact ⟨hne, by omega, by omega⟩
  · rintro ⟨hp, hp2, hpn⟩
    obtain ⟨h, rfl⟩ := hp.odd_of_ne_two hp2
    have h1 : 1 ≤ h := by have := hp.two_le; omega
    have hn : h ≤ n := by omega
    refine ⟨h, ?_, rfl⟩
    rw [Finset.mem_sdiff, Finset.mem_Icc, mem_crossed hn, sundaram_correct h1]
    exact ⟨⟨h1, hn⟩, hp⟩

example : 97 ∈ sundaram 50 := mem_sundaram.mpr ⟨by norm_num, by norm_num, by norm_num⟩
example : 91 ∉ sundaram 50 := fun h =>
  absurd (mem_sundaram.mp h).1 (by norm_num : ¬ Nat.Prime 91)

end LPT
