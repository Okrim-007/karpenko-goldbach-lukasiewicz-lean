import LPT.Karpenko

/-!
# A barrier: Goldbach-type Łukasiewicz matrices are blind to pairs of odd numbers

Family Mₙ(P): Karpenko's even-number implication (§VII.3) in which the antidiagonal clause
x → (n − x) (same parity) is designated **iff P x y**, for an arbitrary decidable predicate P.

* P = "x and y prime"  : Karpenko's Goldbach matrix (§VII.5, natural reading) — `impP_prime`.
* P = "always"         : Karpenko's even-number matrix (tautologies for all even n).

**Barrier theorem.**
(1) n = 2ᵏ  ⇒  a tautology exists, for every P.
(2) n = d·m, m odd ≥ 3, P has no pair of multiples of d  ⇒  no tautology.
(3) If every P-pair consists of odd numbers, then: tautology ⇔ n is a power of 2.
So no property of pairs of odd numbers — in particular Goldbach's — can be detected.
-/

namespace Barrier
open Karpenko Function

variable (P : ℕ → ℕ → Prop) [DecidableRel P]

/-- implication of Mₙ(P) -/
def impP (n x y : ℕ) : ℕ :=
  if 0 < x ∧ x < y ∧ y < n then
    if x + y < n then x
    else if x + y = n then (if x % 2 = y % 2 ∧ P x y then n else x)
    else y
  else if 0 < x ∧ x = y ∧ y < n ∧ x + y ≠ n then y
  else if x ≤ y then n else n - x + y

/-- the Goldbach matrix is the instance P = "both prime" -/
theorem impP_prime (n x y : ℕ) : impP (fun a b => a.Prime ∧ b.Prime) n x y = impG n x y := rfl

def evalP (n : ℕ) (ρ : ℕ → ℕ) : Fm → ℕ
  | .var i => ρ i
  | .neg a => n - evalP n ρ a
  | .imp a b => impP P n (evalP n ρ a) (evalP n ρ b)

def TautP (n : ℕ) (φ : Fm) : Prop := ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) → evalP P n ρ φ = n

/-! ## (2) the obstruction -/

section
variable {P} {n d m : ℕ} (hn : n = d * m) (hm : Odd m) (hd : 1 ≤ d)
  (hP : ∀ x y, 0 < x → x < y → x + y = n → d ∣ x → d ∣ y → x % 2 = y % 2 → ¬ P x y)
include hn hm hd hP

lemma impP_mem {x y : ℕ} (hx : InS n d x) (hy : InS n d y) : InS n d (impP P n x y) := by
  have hhx := no_half hn hm hd hx
  have hdn := dvd_n hn hm hd
  obtain ⟨hx0, hxn, hdx⟩ := hx
  obtain ⟨hy0, hyn, hdy⟩ := hy
  unfold impP
  by_cases hA : 0 < x ∧ x < y ∧ y < n
  · rw [if_pos hA]
    obtain ⟨_, hxy, _⟩ := hA
    by_cases h2 : x + y < n
    · rw [if_pos h2]; exact ⟨hx0, hxn, hdx⟩
    · rw [if_neg h2]
      by_cases h3 : x + y = n
      · rw [if_pos h3]
        by_cases h4 : x % 2 = y % 2 ∧ P x y
        · exact absurd h4.2 (hP x y hx0 hxy h3 hdx hdy h4.1)
        · rw [if_neg h4]; exact ⟨hx0, hxn, hdx⟩
      · rw [if_neg h3]; exact ⟨hy0, hyn, hdy⟩
  · rw [if_neg hA]
    by_cases hB : 0 < x ∧ x = y ∧ y < n ∧ x + y ≠ n
    · rw [if_pos hB]; exact ⟨hy0, hyn, hdy⟩
    · rw [if_neg hB]
      by_cases h6 : x ≤ y
      · exfalso
        rcases Nat.lt_or_ge x y with hlt | hge
        · exact hA ⟨hx0, hlt, hyn⟩
        · exact hB ⟨hx0, by omega, hyn, by omega⟩
      · rw [if_neg h6]
        exact ⟨by omega, by omega, dvd_add (Nat.dvd_sub hdn hdx) hdy⟩

lemma evalP_mem (φ : Fm) {ρ : ℕ → ℕ} (hρ : ∀ i, InS n d (ρ i)) : InS n d (evalP P n ρ φ) := by
  induction φ with
  | var i => exact hρ i
  | neg a ih => exact neg_mem hn hm hd ih
  | imp a b iha ihb => exact impP_mem hn hm hd hP iha ihb

/-- **(2)** no tautology when P has no pair of multiples of d -/
theorem no_tautP (hm3 : 3 ≤ m) (φ : Fm) : ¬ TautP P n φ := by
  intro hT
  have hdS : InS n d d := ⟨by omega, by rw [hn]; nlinarith, dvd_refl d⟩
  have hmem := evalP_mem hn hm hd hP φ (ρ := fun _ => d) (fun _ => hdS)
  have heq := hT (fun _ => d) (fun _ => le_of_lt hdS.2.1)
  exact absurd heq (ne_of_lt hmem.2.1)

end

/-! ## (1) powers of two: a tautology for every P -/

/-- g(x) = ~x → x in Mₙ(P) -/
def gP (n v : ℕ) : ℕ := impP P n (n - v) v

variable {P}

lemma gP_zero (n : ℕ) : gP P n 0 = 0 := by unfold gP impP; split_ifs <;> omega
lemma gP_n (n : ℕ) : gP P n n = n := by unfold gP impP; split_ifs <;> omega
lemma gP_half {n v : ℕ} (hv : 0 < v) (h : 2 * v = n) : gP P n v = n := by
  unfold gP impP; split_ifs <;> omega
lemma gP_small {n v : ℕ} (hv : 0 < v) (h : 2 * v < n) : gP P n v = 2 * v := by
  unfold gP impP; split_ifs <;> omega
lemma gP_big {n v : ℕ} (hv : v < n) (h : n < 2 * v) : gP P n v = n - v ∨ gP P n v = n := by
  unfold gP impP; split_ifs <;> omega
lemma gP_le {n v : ℕ} (hv : v ≤ n) : gP P n v ≤ n := by unfold gP impP; split_ifs <;> omega

lemma gP_dvd {n z e : ℕ} (hz : z ≤ n) (hen : e ∣ n) (hez : e ∣ z) : e ∣ gP P n z := by
  rcases Nat.eq_zero_or_pos z with rfl | hz0
  · rw [gP_zero (P := P)]; exact dvd_zero e
  rcases Nat.lt_or_ge z n with hzn | hzn
  · rcases lt_trichotomy (2 * z) n with h | h | h
    · rw [gP_small (P := P) hz0 h]; exact Dvd.dvd.mul_left hez 2
    · rw [gP_half (P := P) hz0 h]; exact hen
    · rcases gP_big (P := P) hzn h with h' | h' <;> rw [h']
      · exact Nat.dvd_sub hen hez
      · exact hen
  · have : z = n := by omega
    subst this; rw [gP_n (P := P)]; exact hen

lemma dvd_stepP {n j y : ℕ} (hy : y ≤ n) (hn : 2 ^ (j + 1) ∣ n) (hd : 2 ^ j ∣ y) :
    2 ^ (j + 1) ∣ gP P n (gP P n y) ∧ gP P n (gP P n y) ≤ n := by
  have hn' : 2 ^ j ∣ n := (pow_dvd_pow 2 (Nat.le_succ j)).trans hn
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  refine ⟨?_, gP_le (P := P) (gP_le (P := P) hy)⟩
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · rw [gP_zero (P := P), gP_zero (P := P)]; exact dvd_zero _
  rcases Nat.lt_or_ge y n with hyn | hyn
  · rcases lt_trichotomy (2 * y) n with h | h | h
    · rw [gP_small (P := P) hy0 h]
      exact gP_dvd (P := P) (by omega) hn (by rw [hpow]; exact mul_dvd_mul_left 2 hd)
    · rw [gP_half (P := P) hy0 h, gP_n (P := P)]; exact hn
    · rcases gP_big (P := P) hyn h with h' | h'
      · rw [h', gP_small (P := P) (by omega) (by omega), hpow]
        exact mul_dvd_mul_left 2 (Nat.dvd_sub hn' hd)
      · rw [h', gP_n (P := P)]; exact hn
  · have : y = n := by omega
    subst this; rw [gP_n (P := P), gP_n (P := P)]; exact hn

lemma dvd_iterP {n v x : ℕ} (hn : 2 ^ v ∣ n) (hx : x ≤ n) :
    ∀ j, j ≤ v → 2 ^ j ∣ (gP P n)^[2 * j] x ∧ (gP P n)^[2 * j] x ≤ n := by
  intro j
  induction j with
  | zero => intro _; simp [hx]
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, iterate_succ_apply', iterate_succ_apply']
    exact dvd_stepP h2 ((pow_dvd_pow 2 hj).trans hn) h1

variable (P)

lemma evalP_gF (n : ℕ) (ρ : ℕ → ℕ) : ∀ j, evalP P n ρ (gF j) = (gP P n)^[j] (ρ 0)
  | 0 => rfl
  | j + 1 => by
    rw [iterate_succ_apply', ← evalP_gF n ρ j]
    rfl

/-- **(1)** for n = 2ᵏ the formula g²ᵏ(x) → g²ᵏ(x) is a tautology of Mₙ(P), for every P -/
theorem tautP_pow_two (k : ℕ) : TautP P (2 ^ k) (.imp (gF (2 * k)) (gF (2 * k))) := by
  intro ρ hρ
  show impP P (2 ^ k) (evalP P (2 ^ k) ρ (gF (2 * k))) (evalP P (2 ^ k) ρ (gF (2 * k))) = 2 ^ k
  rw [evalP_gF]
  have hn0 : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
  obtain ⟨hd, hle⟩ := dvd_iterP (P := P) (n := 2 ^ k) (v := k) dvd_rfl (hρ 0) k le_rfl
  have hval : (gP P (2 ^ k))^[2 * k] (ρ 0) = 0 ∨ (gP P (2 ^ k))^[2 * k] (ρ 0) = 2 ^ k := by
    rcases Nat.eq_zero_or_pos ((gP P (2 ^ k))^[2 * k] (ρ 0)) with h | h
    · exact Or.inl h
    · right
      have := Nat.le_of_dvd h hd
      omega
  rcases hval with h | h <;> rw [h] <;> unfold impP <;> split_ifs <;> omega

/-! ## (3) blindness to pairs of odd numbers -/

/-- **Barrier theorem.** If every pair designated by P consists of odd numbers, then Mₙ(P)
(n ≥ 3) has a tautology iff n is a power of 2.  Hence the existence of tautologies in this
family cannot depend on any property of pairs of odd numbers — Goldbach pairs included. -/
theorem odd_pair_blind (hP : ∀ x y, P x y → Odd x) (n : ℕ) (hn : 3 ≤ n) :
    (∃ φ, TautP P n φ) ↔ ∃ k, n = 2 ^ k := by
  constructor
  · rintro ⟨φ, hφ⟩
    by_contra hne
    push Not at hne
    obtain ⟨v, m, hm, hnm⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
    have hm3 : 3 ≤ m := by
      rcases hm with ⟨j, rfl⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact absurd (by simpa using hnm) (hne v)
      · omega
    refine no_tautP (d := 2 ^ v) (m := m) hnm hm Nat.one_le_two_pow ?_ hm3 φ hφ
    intro x y hx0 hxy hsum hdx hdy hpar hPxy
    obtain ⟨t, ht⟩ := hP x y hPxy
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · -- n = m odd, but x + y = n with x ≡ y (mod 2)
      obtain ⟨s, hs⟩ := hm
      simp at hnm
      omega
    · -- 2 ∣ 2ᵛ ∣ x, contradicting x odd
      have h2 : 2 ∣ x := (dvd_pow_self 2 (by omega)).trans hdx
      omega
  · rintro ⟨k, rfl⟩
    exact ⟨_, tautP_pow_two P k⟩

/-- Goldbach instance: P = "both prime" designates only odd pairs for n ≥ 6 … and in general
the prime 2 can only occur in the pair (2, 2), i.e. n = 4.  We record the clean special case
of P = "both odd primes". -/
theorem goldbach_blind (n : ℕ) (hn : 3 ≤ n) :
    (∃ φ, TautP (fun a b => a.Prime ∧ b.Prime ∧ Odd a) n φ) ↔ ∃ k, n = 2 ^ k :=
  odd_pair_blind _ (fun _ _ h => h.2.2) n hn

end Barrier
