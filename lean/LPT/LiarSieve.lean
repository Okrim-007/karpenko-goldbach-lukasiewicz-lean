import Mathlib

/-!
# The Łukasiewicz liar on frames, and the divisibility frame (parity barrier dictionary)

Hsiung-style frames `R : W → W → Prop`; a Łukasiewicz-valued assignment `t : W → ℝ` realises
the liar `L ↔ ¬T⌜L⌝` iff along every edge `u R v` we have `t v = 1 - t u`
(T-schema relativised to the frame, Łukasiewicz negation).

* `odd_closed_walk_half`: on any closed walk of odd length (edges in either direction) the
  liar is forced to the value `1/2`.
* `bipartite_liar`: on a frame with a 2-colouring, every `c` gives an admissible assignment.
* `hasse_liar`: on the divisibility frame `n → p * n` (p prime) the admissible assignments are
  exactly `t n = 1/2 + (t 1 - 1/2) λ(n)`, λ = Liouville.  Doubled: `2 t n = 1 + (2 t 1 - 1) λ n`,
  i.e. Bombieri's family `aₙ = 1 + (1 - ϑ) λ(n)` (Opera de Cribro, Thm 16.1); the classical
  (two-valued) assignments are Selberg's sequences `1 ± λ(n)` (`hasse_liar_classical`).
* `hasse_liar_forced`: one extra liar edge inside a parity class (an odd closed walk) forces
  `t ≡ 1/2`, i.e. ϑ = 1 — the value required by primes.
-/

namespace LiarSieve
open ArithmeticFunction

/-- Łukasiewicz liar admissibility on a frame. -/
def LiarAdm {W : Type*} (R : W → W → Prop) (t : W → ℝ) : Prop :=
  ∀ u v, R u v → t v = 1 - t u

theorem walk_alt {W : Type*} {R : W → W → Prop} {t : W → ℝ} (ht : LiarAdm R t)
    (f : ℕ → W) (L : ℕ) (hf : ∀ i < L, R (f i) (f (i + 1)) ∨ R (f (i + 1)) (f i)) :
    ∀ i ≤ L, t (f i) - 1 / 2 = (-1) ^ i * (t (f 0) - 1 / 2) := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := ih (by omega)
    have hstep : t (f (i + 1)) = 1 - t (f i) := by
      rcases hf i (by omega) with h | h
      · exact ht _ _ h
      · have := ht _ _ h; linarith
    rw [hstep]
    linear_combination (-1 : ℝ) * h1

/-- An odd closed walk forces the liar to `1/2`. -/
theorem odd_closed_walk_half {W : Type*} {R : W → W → Prop} {t : W → ℝ} (ht : LiarAdm R t)
    (f : ℕ → W) (L : ℕ) (hf : ∀ i < L, R (f i) (f (i + 1)) ∨ R (f (i + 1)) (f i))
    (hL : Odd L) (hcl : f L = f 0) : t (f 0) = 1 / 2 := by
  have h := walk_alt ht f L hf L le_rfl
  rw [hcl, hL.neg_one_pow] at h
  linarith

/-- On a 2-coloured frame every value `c` extends to an admissible liar assignment. -/
theorem bipartite_liar {W : Type*} (R : W → W → Prop) (col : W → Bool)
    (hcol : ∀ u v, R u v → col v ≠ col u) (c : ℝ) :
    LiarAdm R (fun w => if col w then c else 1 - c) := by
  intro u v huv
  have := hcol u v huv
  cases hu : col u <;> cases hv : col v <;> simp_all

/-- Liouville's function, real-valued. -/
noncomputable def lam (n : ℕ) : ℝ := (-1) ^ (cardFactors n)

theorem lam_one : lam 1 = 1 := by simp [lam]

theorem lam_prime_mul {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) : lam (p * m) = - lam m := by
  simp only [lam]
  rw [cardFactors_mul hp.ne_zero hm, cardFactors_apply_prime hp, pow_add]
  ring

/-- **Liar on the divisibility frame.** -/
theorem hasse_liar (t : ℕ → ℝ) (ht : ∀ p n, p.Prime → 1 ≤ n → t (p * n) = 1 - t n) :
    ∀ n, 1 ≤ n → t n - 1 / 2 = lam n * (t 1 - 1 / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge 1 n with h | h
    · have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      have hm0 : m ≠ 0 := by
        rintro rfl; simp at hm; omega
      have hmlt : m < n := by
        have h2 := hp.two_le
        have : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        calc m < 2 * m := by omega
          _ ≤ n.minFac * m := Nat.mul_le_mul_right m h2
          _ = n := hm.symm
      have ih' := ih m hmlt (Nat.one_le_iff_ne_zero.mpr hm0)
      have e1 : t n = 1 - t m := by
        rw [hm]; exact ht _ m hp (Nat.one_le_iff_ne_zero.mpr hm0)
      have e2 : lam n = - lam m := by rw [hm]; exact lam_prime_mul hp hm0
      rw [e1, e2]
      linear_combination (-1 : ℝ) * ih'
    · obtain rfl : n = 1 := by omega
      simp [lam_one]

/-- Converse: every value at `1` gives an admissible assignment. -/
theorem hasse_liar_adm (c : ℝ) :
    ∀ p n, p.Prime → 1 ≤ n →
      (1 / 2 + lam (p * n) * (c - 1 / 2)) = 1 - (1 / 2 + lam n * (c - 1 / 2)) := by
  intro p n hp hn
  rw [lam_prime_mul hp (by omega)]
  ring

/-- Doubled form: Bombieri's family `aₙ = 1 + (1 - ϑ) λ(n)` with `ϑ = 2 t(p) = 2 - 2 t(1)`. -/
theorem hasse_liar_bombieri (t : ℕ → ℝ) (ht : ∀ p n, p.Prime → 1 ≤ n → t (p * n) = 1 - t n) :
    ∀ n, 1 ≤ n → 2 * t n = 1 + (2 * t 1 - 1) * lam n := by
  intro n hn
  have := hasse_liar t ht n hn
  linear_combination 2 * this

/-- Classical (two-valued) assignments are exactly Selberg's sequences `1 ± λ`. -/
theorem hasse_liar_classical (t : ℕ → ℝ) (ht : ∀ p n, p.Prime → 1 ≤ n → t (p * n) = 1 - t n)
    (h01 : t 1 = 0 ∨ t 1 = 1) :
    (∀ n, 1 ≤ n → 2 * t n = 1 - lam n) ∨ (∀ n, 1 ≤ n → 2 * t n = 1 + lam n) := by
  rcases h01 with h | h
  · left; intro n hn; have := hasse_liar_bombieri t ht n hn; rw [h] at this; linarith
  · right; intro n hn; have := hasse_liar_bombieri t ht n hn; rw [h] at this; linarith

/-- One liar edge inside a parity class (closing an odd walk) forces `t ≡ 1/2` (ϑ = 1). -/
theorem hasse_liar_forced (t : ℕ → ℝ) (ht : ∀ p n, p.Prime → 1 ≤ n → t (p * n) = 1 - t n)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hpar : lam a = lam b) (hedge : t b = 1 - t a) :
    ∀ n, 1 ≤ n → t n = 1 / 2 := by
  have hA := hasse_liar t ht a ha
  have hB := hasse_liar t ht b hb
  have hlam : lam a = 1 ∨ lam a = -1 := by
    simp only [lam]; rcases neg_one_pow_eq_or ℝ (cardFactors a) with h | h <;> simp [h]
  have hc : t 1 = 1 / 2 := by
    rw [hpar] at hA
    rcases hlam with h | h <;> rw [hpar] at h <;> rw [h] at hA hB <;> linarith
  intro n hn
  have := hasse_liar t ht n hn
  rw [hc] at this
  linarith

/-! ## Mixtures and uniform extremality (Selberg–Bombieri principle) -/

/-- Every Łukasiewicz liar assignment on the divisibility frame is the convex combination,
with weight `t 1`, of the two classical (Selberg) assignments `(1 ± λ)/2`. -/
theorem hasse_liar_mixture (t : ℕ → ℝ) (ht : ∀ p n, p.Prime → 1 ≤ n → t (p * n) = 1 - t n) :
    ∀ n, 1 ≤ n → t n = t 1 * ((1 + lam n) / 2) + (1 - t 1) * ((1 - lam n) / 2) := by
  intro n hn
  have := hasse_liar t ht n hn
  linear_combination this

/-- Uniform validity of an affine statement in `ϑ ∈ [0,2]` is decided at the two endpoints
(the classical liar assignments). -/
theorem affine_extremal (a b : ℝ) :
    (∀ ϑ : ℝ, 0 ≤ ϑ → ϑ ≤ 2 → 0 ≤ a + b * (1 - ϑ)) ↔ (0 ≤ a + b ∧ 0 ≤ a - b) := by
  constructor
  · intro h
    refine ⟨by have := h 0 le_rfl (by norm_num); linarith,
            by have := h 2 (by norm_num) le_rfl; linarith⟩
  · rintro ⟨h1, h2⟩ ϑ h0 h2'
    have e : a + b * (1 - ϑ) = (1 - ϑ / 2) * (a + b) + (ϑ / 2) * (a - b) := by ring
    rw [e]
    have : 0 ≤ 1 - ϑ / 2 := by linarith
    have : 0 ≤ ϑ / 2 := by linarith
    positivity

/-- An asymptotic formula (equality) holds uniformly on `[0,2]` iff the parity-odd part vanishes
(`G₋ = 0` in Opera de Cribro, Cor. 16.10). -/
theorem affine_uniform_eq (a b : ℝ) :
    (∀ ϑ : ℝ, 0 ≤ ϑ → ϑ ≤ 2 → a + b * (1 - ϑ) = 0) ↔ (a = 0 ∧ b = 0) := by
  constructor
  · intro h
    have h0 := h 0 le_rfl (by norm_num)
    have h2 := h 2 (by norm_num) le_rfl
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩ ϑ _ _; ring

/-- Parity barricade for primes: weight `g` only on `P₁` gives `G₊ = g`, `G₋ = -g`, so the sum is
`g ϑ`; no positive lower bound holds uniformly. -/
theorem prime_no_uniform_lower (g c : ℝ) (h : ∀ ϑ : ℝ, 0 ≤ ϑ → ϑ ≤ 2 → c ≤ g + (-g) * (1 - ϑ)) :
    c ≤ 0 := by
  have := h 0 le_rfl (by norm_num); linarith

end LiarSieve
