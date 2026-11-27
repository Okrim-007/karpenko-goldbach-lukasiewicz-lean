import LPT.OneGen

/-!
# Satisfiability sees what validity cannot

The barrier theorem (`Barrier.odd_pair_blind`, `Barrier.taut_iff_marked`) shows that the
*existence of tautologies* in Mₙ(P) only sees divisibility.  Here we show the dual picture:
one fixed one-variable formula

  ρ(x) = ~((x → ~x) → (x → x)),   τ(x) = ~ρ(x) → ρ(x)

takes the designated value n at v **iff v is the smaller member of a P-pair (v, n − v)
of equal parity**.  Hence τ is *satisfiable* in Mₙ(P) iff P marks a pair, and for the
Goldbach matrix: τ is satisfiable in Mₙ(G) iff n is a sum of two distinct primes of equal
parity.  The formula does not depend on n.
-/

namespace Barrier
open Karpenko

variable (P : ℕ → ℕ → Prop) [DecidableRel P]

/-- ρ(x) = ~((x → ~x) → (x → x)) -/
def rhoF : Fm := .neg (.imp (.imp (.var 0) (.neg (.var 0))) (.imp (.var 0) (.var 0)))

/-- τ(x) = ~ρ(x) → ρ(x) -/
def tauF : Fm := .imp (.neg rhoF) rhoF

/-- v is the smaller member of a P-pair of equal parity -/
def IsPair (n v : ℕ) : Prop := 0 < v ∧ v < n - v ∧ v % 2 = (n - v) % 2 ∧ P v (n - v)

variable {P}

/-- the only ways an implication can take the designated value -/
lemma impP_eq_top {n x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (h : impP P n x y = n) :
    x = 0 ∨ y = n ∨ (x = y ∧ x + y = n) ∨
      (0 < x ∧ x < y ∧ x + y = n ∧ x % 2 = y % 2 ∧ P x y) := by
  unfold impP at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 <;> first
    | omega
    | exact Or.inr (Or.inr (Or.inr ⟨h1.1, h1.2.1, h3, h4.1, h4.2⟩))

/-- value of τ at v, written with impP -/
lemma eval_tau (n : ℕ) (ρ : ℕ → ℕ) :
    evalP P n ρ tauF =
      impP P n (n - (n - impP P n (impP P n (ρ 0) (n - ρ 0)) (impP P n (ρ 0) (ρ 0))))
        (n - impP P n (impP P n (ρ 0) (n - ρ 0)) (impP P n (ρ 0) (ρ 0))) := rfl

theorem tau_iff_pair {n : ℕ} (hn : 0 < n) {ρ : ℕ → ℕ} (hρ : ρ 0 ≤ n) :
    evalP P n ρ tauF = n ↔ IsPair P n (ρ 0) := by
  rw [eval_tau]
  set v := ρ 0 with hv
  unfold IsPair
  rcases Nat.eq_zero_or_pos v with h0 | hpos
  · -- v = 0
    have e1 : impP P n v (n - v) = n := by unfold impP; split_ifs <;> omega
    have e2 : impP P n v v = n := by unfold impP; split_ifs <;> omega
    rw [e1, e2]
    have e3 : impP P n n n = n := by unfold impP; split_ifs <;> omega
    rw [e3]
    have e4 : impP P n (n - (n - n)) (n - n) = 0 := by unfold impP; split_ifs <;> omega
    rw [e4]; omega
  rcases lt_trichotomy (2 * v) n with hlt | heq | hgt
  · -- 0 < v < n/2
    have e2 : impP P n v v = v := by unfold impP; split_ifs <;> omega
    by_cases hp : v % 2 = (n - v) % 2 ∧ P v (n - v)
    · have e1 : impP P n v (n - v) = n := by
        unfold impP; split_ifs <;> omega
      rw [e1, e2]
      have e3 : impP P n n v = v := by unfold impP; split_ifs <;> omega
      rw [e3]
      have e4 : n - (n - v) = v := by omega
      rw [e4]
      have e5 : impP P n v (n - v) = n := e1
      rw [e5]
      exact ⟨fun _ => ⟨hpos, by omega, hp.1, hp.2⟩, fun _ => rfl⟩
    · have e1 : impP P n v (n - v) = v := by
        unfold impP; split_ifs <;> omega
      rw [e1, e2, e2]
      have e4 : n - (n - v) = v := by omega
      rw [e4, e1]
      constructor
      · intro h; omega
      · intro h; exact absurd ⟨h.2.2.1, h.2.2.2⟩ hp
  · -- liar v = n/2
    have e1 : impP P n v (n - v) = n := by unfold impP; split_ifs <;> omega
    have e2 : impP P n v v = n := by unfold impP; split_ifs <;> omega
    rw [e1, e2]
    have e3 : impP P n n n = n := by unfold impP; split_ifs <;> omega
    rw [e3]
    have e4 : impP P n (n - (n - n)) (n - n) = 0 := by unfold impP; split_ifs <;> omega
    rw [e4]; omega
  · rcases Nat.lt_or_ge v n with hvn | hvn
    · -- n/2 < v < n
      have e2 : impP P n v v = v := by unfold impP; split_ifs <;> omega
      have e1 : impP P n v (n - v) = 2 * n - 2 * v := by unfold impP; split_ifs <;> omega
      rw [e1, e2]
      -- w = (2n - 2v) → v lies strictly between n/2 and n
      have hw : n < 2 * impP P n (2 * n - 2 * v) v ∧ impP P n (2 * n - 2 * v) v < n := by
        unfold impP; split_ifs <;> omega
      set w := impP P n (2 * n - 2 * v) v
      constructor
      · intro h
        rcases impP_eq_top (P := P) (by omega) (by omega) h with h' | h' | h' | h' <;> omega
      · intro h; omega
    · -- v = n
      have hvn' : v = n := by omega
      have e1 : impP P n v (n - v) = 0 := by unfold impP; split_ifs <;> omega
      have e2 : impP P n v v = n := by unfold impP; split_ifs <;> omega
      rw [e1, e2]
      have e3 : impP P n 0 n = n := by unfold impP; split_ifs <;> omega
      rw [e3]
      have e4 : impP P n (n - (n - n)) (n - n) = 0 := by unfold impP; split_ifs <;> omega
      rw [e4]; omega

/-- **Satisfiability theorem.** τ is satisfiable in Mₙ(P) iff P marks a pair. -/
theorem tau_sat_iff {n : ℕ} (hn : 0 < n) :
    (∃ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) ∧ evalP P n ρ tauF = n) ↔ ∃ v, IsPair P n v := by
  constructor
  · rintro ⟨ρ, hρ, h⟩
    exact ⟨ρ 0, (tau_iff_pair hn (hρ 0)).1 h⟩
  · rintro ⟨v, hv⟩
    refine ⟨fun _ => v, fun _ => by show v ≤ n; unfold IsPair at hv; omega, ?_⟩
    exact (tau_iff_pair (ρ := fun _ => v) hn (by unfold IsPair at hv; omega)).2 hv

/-! ## The Goldbach matrix -/

/-- Goldbach, distinct-primes version: every even n ≥ 8 is p + q with primes p < q. -/
def GoldbachDistinct : Prop :=
  ∀ n, 8 ≤ n → Even n → ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = n

/-- for even n ≥ 8, τ is satisfiable in Mₙ(G) iff n is a sum of two distinct primes -/
theorem tau_sat_goldbach {n : ℕ} (h8 : 8 ≤ n) (he : Even n) :
    (∃ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) ∧ evalP (fun a b => a.Prime ∧ b.Prime) n ρ tauF = n) ↔
      ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = n := by
  rw [tau_sat_iff (by omega)]
  constructor
  · rintro ⟨v, hv0, hvlt, -, hp, hq⟩
    exact ⟨v, n - v, hp, hq, hvlt, by omega⟩
  · rintro ⟨p, q, hp, hq, hpq, hs⟩
    obtain ⟨k, hk⟩ := he
    have hq2 : q ≠ 2 := by have := hp.two_le; omega
    have hp2 : p ≠ 2 := by
      intro h2
      have : 2 ∣ q := ⟨k - 1, by omega⟩
      exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 this).symm
    have hpo := hp.eq_one_or_self_of_dvd 2
    have hqo := hq.eq_one_or_self_of_dvd 2
    have hpodd : p % 2 = 1 := by
      by_contra hc
      have : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hpo this with h | h <;> omega
    have hqodd : q % 2 = 1 := by
      by_contra hc
      have : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hqo this with h | h <;> omega
    have hqn : n - p = q := by omega
    refine ⟨p, hp.pos, by omega, by rw [hqn]; omega, hp, by rw [hqn]; exact hq⟩

/-- **Goldbach as a satisfiability statement**: GoldbachDistinct holds iff the single
formula τ is satisfiable in every Mₙ(G), n even ≥ 8 (equivalently, in their direct product). -/
theorem goldbach_iff_tau_sat :
    GoldbachDistinct ↔ ∀ n, 8 ≤ n → Even n →
      ∃ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) ∧ evalP (fun a b => a.Prime ∧ b.Prime) n ρ tauF = n := by
  constructor
  · intro h n h8 he; exact (tau_sat_goldbach h8 he).2 (h n h8 he)
  · intro h n h8 he; exact (tau_sat_goldbach h8 he).1 (h n h8 he)

end Barrier
