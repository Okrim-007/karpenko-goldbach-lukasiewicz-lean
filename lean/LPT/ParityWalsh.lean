import Mathlib
import LPT.LiarSieve

/-!
# Walsh parity identity and the Hsiung dictionary (note 3)

* `walsh_complement`: for `f` on the Boolean cube `Finset (Fin n)`,
  `∑ₓ f x · f (xᶜ) = 2ⁿ · ∑_S f̂(S)² (-1)^{|S|}`.
  With `x ↔` binary digits of `x < 2ⁿ` and `xᶜ ↔ (2ⁿ-1) - x` this is
  `C(2ⁿ-1) = 2ⁿ Σ_S (-1)^{|S|} λ̂(S)²` (the bridge to ℕ is elementary, not formalised).
* Hsiung dictionary (`Prop. atoms`): period sets closed under multiples; removing `q` from
  `ℕ≥2` keeps closure iff `q` is prime (`remove_closed_iff`); every proper closed subset of `ℕ≥2`
  misses some prime (`exists_prime_atom`); readings of the Liar / Chen / prime degrees on the
  cycle `C_{Ω(m)}` (`prime_degree_iff`, `chen_degree_iff`, `liar_degree_iff`, `inf_liar_chen`).
* `liar_cycle_even`: the classical Liar on a directed cycle of length `L` needs `L` even.
-/

namespace ParityWalsh
open Finset

variable {n : ℕ}

/-- `±1` sign of coordinate `i` in `x`. -/
def sg (x : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ x then -1 else 1

/-- Walsh character `χ_S(x) = (-1)^{|S ∩ x|}`. -/
def chi (S x : Finset (Fin n)) : ℝ := ∏ i ∈ S, sg x i

/-- Walsh–Fourier coefficient. -/
noncomputable def hat (f : Finset (Fin n) → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ x : Finset (Fin n), f x * chi S x) / 2 ^ n

theorem chi_eq_pow (S x : Finset (Fin n)) : chi S x = (-1) ^ (S ∩ x).card := by
  unfold chi sg
  rw [Finset.prod_ite_mem, Finset.prod_const]

/-- Orthogonality with the parity twist: the sum vanishes unless `y = xᶜ`. -/
theorem sum_chi_chi_neg (x y : Finset (Fin n)) :
    ∑ S : Finset (Fin n), chi S x * chi S y * (-1) ^ S.card =
      if y = univ \ x then 2 ^ n else 0 := by
  have hterm : ∀ S : Finset (Fin n),
      chi S x * chi S y * (-1) ^ S.card = ∏ i ∈ S, (sg x i * sg y i * (-1)) := by
    intro S
    unfold chi
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [hterm]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  split_ifs with h
  · subst h
    have : ∀ i ∈ (univ : Finset (Fin n)), 1 + sg x i * sg (univ \ x) i * (-1) = (2 : ℝ) := by
      intro i _
      unfold sg
      by_cases hi : i ∈ x <;> simp [hi] <;> norm_num
    rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · apply Finset.prod_eq_zero_iff.mpr
    have : ∃ i, (i ∈ x ↔ i ∈ y) := by
      by_contra hne
      push_neg at hne
      apply h
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      have := hne i
      tauto
    obtain ⟨i, hi⟩ := this
    refine ⟨i, Finset.mem_univ _, ?_⟩
    unfold sg
    by_cases hx : i ∈ x
    · have hy : i ∈ y := hi.mp hx
      simp [hx, hy]
    · have hy : i ∉ y := fun h' => hx (hi.mpr h')
      simp [hx, hy]

/-- **Walsh parity identity.** -/
theorem walsh_complement (f : Finset (Fin n) → ℝ) :
    ∑ x, f x * f (univ \ x) = 2 ^ n * ∑ S, (hat f S) ^ 2 * (-1) ^ S.card := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have expand : ∀ S : Finset (Fin n), (hat f S) ^ 2 * (-1) ^ S.card =
      (∑ x, ∑ y, f x * f y * (chi S x * chi S y * (-1) ^ S.card)) / (2 ^ n) ^ 2 := by
    intro S
    unfold hat
    rw [div_pow, sq, Finset.sum_mul_sum, div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro y _
    ring
  simp_rw [expand]
  rw [← Finset.sum_div, Finset.sum_comm]
  have inner : ∀ x : Finset (Fin n),
      ∑ S : Finset (Fin n), ∑ y, f x * f y * (chi S x * chi S y * (-1) ^ S.card) =
        2 ^ n * (f x * f (univ \ x)) := by
    intro x
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_chi_chi_neg]
    simp [mul_comm, mul_left_comm]
  simp_rw [inner]
  rw [← Finset.mul_sum]
  field_simp

/-! ## Hsiung dictionary -/

/-- A period set: closed under positive multiples. -/
def MulClosed (S : Set ℕ) : Prop := ∀ m ∈ S, ∀ k, 1 ≤ k → k * m ∈ S

/-- Removing `q ≥ 2` from `ℕ≥2` keeps closure under multiples iff `q` is prime. -/
theorem remove_closed_iff (q : ℕ) (hq : 2 ≤ q) :
    MulClosed ({m | 2 ≤ m} \ {q}) ↔ q.Prime := by
  constructor
  · intro h
    by_contra hp
    obtain ⟨a, ⟨b, hb⟩, ha2, haq⟩ := Nat.exists_dvd_of_not_prime2 hq hp
    have hb1 : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · subst h0; simp at hb; omega
      · exact h0
    have hmem : a ∈ ({m | 2 ≤ m} \ {q} : Set ℕ) := by
      simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff]; omega
    have := h a hmem b hb1
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff] at this
    exact this.2 (by rw [hb]; ring)
  · intro hp m hm k hk
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff] at hm ⊢
    refine ⟨by nlinarith [hm.1], ?_⟩
    intro heq
    have hdvd : m ∣ q := ⟨k, by rw [← heq]; ring⟩
    rcases hp.eq_one_or_self_of_dvd m hdvd with h1 | h1
    · omega
    · exact hm.2 h1

/-- Every closed set of periods `S ⊆ ℕ≥2` other than `ℕ≥2` misses some prime, hence lies
below an atom `ℕ≥2 ∖ {q}`. -/
theorem exists_prime_atom (S : Set ℕ) (hS : MulClosed S) (hsub : S ⊆ {m | 2 ≤ m})
    (hne : S ≠ {m | 2 ≤ m}) : ∃ q, q.Prime ∧ S ⊆ {m | 2 ≤ m} \ {q} := by
  have : ∃ m, 2 ≤ m ∧ m ∉ S := by
    by_contra h
    push_neg at h
    exact hne (Set.Subset.antisymm hsub (fun m hm => h m hm))
  obtain ⟨m, hm2, hmS⟩ := this
  obtain ⟨q, hq, ⟨c, hc⟩⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hqS : q ∉ S := by
    intro hqS
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0; simp at hc; omega
      · exact h0
    have := hS q hqS c hc1
    rw [mul_comm, ← hc] at this
    exact hmS this
  refine ⟨q, hq, fun x hx => ?_⟩
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff]
  exact ⟨hsub hx, fun h => hqS (h ▸ hx)⟩

open ArithmeticFunction

/-- Prime degree (`Per = ℕ≥2`): paradoxical in `C_{Ω(m)}` iff `m` is prime (`m ≥ 2`). -/
theorem prime_degree_iff (m : ℕ) (hm : 2 ≤ m) :
    cardFactors m ∉ {k | 2 ≤ k} ↔ m.Prime := by
  rw [← cardFactors_eq_one_iff_prime]
  have := (cardFactors_pos_iff_one_lt (n := m)).mpr (by omega)
  simp only [Set.mem_setOf_eq, not_le]
  omega

/-- Chen degree (`Per = ℕ≥3`): paradoxical iff `Ω(m) ≤ 2`. -/
theorem chen_degree_iff (m : ℕ) : cardFactors m ∉ {k | 3 ≤ k} ↔ cardFactors m ≤ 2 := by
  simp only [Set.mem_setOf_eq, not_le]; omega

/-- Liar degree (`Per = 2ℤ⁺`): paradoxical iff `λ(m) = -1` (`m ≥ 2`). -/
theorem liar_degree_iff (m : ℕ) (hm : 2 ≤ m) :
    cardFactors m ∉ {k | 2 ≤ k ∧ Even k} ↔ LiarSieve.lam m = -1 := by
  have hpos := (cardFactors_pos_iff_one_lt (n := m)).mpr (by omega)
  simp only [Set.mem_setOf_eq, LiarSieve.lam, not_and]
  constructor
  · intro h
    have hodd : Odd (cardFactors m) := by
      rcases Nat.even_or_odd (cardFactors m) with he | ho
      · exact absurd he (h (by rcases he with ⟨r, hr⟩; omega))
      · exact ho
    exact hodd.neg_one_pow
  · intro h h2 he
    rw [he.neg_one_pow] at h
    norm_num at h

/-- `prime = inf(Liar, Chen)`: union of the period sets. -/
theorem inf_liar_chen (m : ℕ) (hm : 2 ≤ m) :
    cardFactors m ∉ ({k | 3 ≤ k} ∪ {k | 2 ≤ k ∧ Even k}) ↔ m.Prime := by
  rw [← prime_degree_iff m hm]
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le, not_and]
  constructor
  · rintro ⟨h3, he⟩
    by_contra hc
    have h2 : cardFactors m = 2 := by omega
    exact he (by omega) (by rw [h2]; decide)
  · intro h
    exact ⟨by omega, fun h2 => absurd h2 (by omega)⟩

/-- The classical Liar on a directed cycle of length `L` is consistent only if `L` is even. -/
theorem liar_cycle_even (t : ℕ → Bool) (h : ∀ i, t (i + 1) = !t i) (L : ℕ)
    (hc : t L = t 0) : Even L := by
  have key : ∀ i, t i = if Even i then t 0 else !t 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [h i, ih]
      by_cases he : Even i
      · have : ¬ Even (i + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
        simp [he, this]
      · have : Even (i + 1) := by rw [Nat.even_add_one]; exact he
        simp [he, this]
  by_contra hL
  rw [key L, if_neg hL] at hc
  cases h0 : t 0 <;> simp [h0] at hc

end ParityWalsh
