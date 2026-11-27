import LPT.Family

/-!
# The logical channels see only the Aut(ℤ/n)-type of the designated set

(Gorbatov, ch. 7: a "type" is an orbit under a symmetry group.)  Multiplication by a unit u of
ℤ/n permutes (0, n), preserves every subgroup, and fixes the liar n/2.  Hence:

* `local_unit_invariant`: the local criterion of `taut_iff_local` ("D meets every atom") holds
  for D iff it holds for u·D;
* `taut_unit_invariant`: if D_n(P') = u·D_n(P), then M_n(P) has a tautology iff M_n(P') has;
* `liar_unit`, `sat_unit_invariant`: the same for satisfiability of τ ("D has a non-liar point").
-/

namespace Barrier
open Karpenko

/-- u·D mod n -/
def uImg (n u : ℕ) (D : ℕ → Prop) (x : ℕ) : Prop := ∃ y, D y ∧ x = u * y % n

lemma dvd_unit_iff {n u d y : ℕ} (hu : Nat.Coprime u n) (hd : d ∣ n) :
    d ∣ u * y % n ↔ d ∣ y := by
  rw [Nat.dvd_mod_iff hd]
  exact (Nat.Coprime.coprime_dvd_right hd hu).symm.dvd_mul_left

/-- the local criterion is invariant under multiplication by a unit -/
theorem local_unit_invariant {n u : ℕ} (hu : Nat.Coprime u n) (D : ℕ → Prop) :
    (∀ p, p.Prime → p ∣ n → ∃ x, D x ∧ n / p ∣ x) ↔
      (∀ p, p.Prime → p ∣ n → ∃ x, uImg n u D x ∧ n / p ∣ x) := by
  constructor
  · intro h p hp hpn
    obtain ⟨y, hy, hdy⟩ := h p hp hpn
    exact ⟨u * y % n, ⟨y, hy, rfl⟩, (dvd_unit_iff hu (Nat.div_dvd_of_dvd hpn)).2 hdy⟩
  · intro h p hp hpn
    obtain ⟨x, ⟨y, hy, rfl⟩, hdx⟩ := h p hp hpn
    exact ⟨y, hy, (dvd_unit_iff hu (Nat.div_dvd_of_dvd hpn)).1 hdx⟩

/-- **validity sees only the Aut(ℤ/n)-type of D_n(P)** -/
theorem taut_unit_invariant {P P' : ℕ → ℕ → Prop} [DecidableRel P] [DecidableRel P']
    {n u : ℕ} (hn : 0 < n) (hu : Nat.Coprime u n)
    (hD : ∀ x, Dpt P' n x ↔ uImg n u (Dpt P n) x) :
    (∃ φ, TautP P n φ) ↔ (∃ φ, TautP P' n φ) := by
  rw [taut_iff_local n hn, taut_iff_local n hn, local_unit_invariant hu]
  constructor
  · intro h p hp hpn
    obtain ⟨x, hx, hdx⟩ := h p hp hpn
    exact ⟨x, (hD x).2 hx, hdx⟩
  · intro h p hp hpn
    obtain ⟨x, hx, hdx⟩ := h p hp hpn
    exact ⟨x, (hD x).1 hx, hdx⟩

/-- a unit fixes the liar and nothing else maps onto it -/
lemma liar_unit {n u y : ℕ} (hu : Nat.Coprime u n) (hy : y < n) :
    2 * (u * y % n) = n ↔ 2 * y = n := by
  constructor
  · intro h
    -- n is even and n/2 ∣ u·y mod n, hence n/2 ∣ y, so y ∈ {0, n/2}; y = 0 gives 0 = n
    have hn2 : n / 2 ∣ n := ⟨2, by omega⟩
    have h1 : n / 2 ∣ u * y % n := ⟨1, by omega⟩
    have h2 := (dvd_unit_iff hu hn2).1 h1
    obtain ⟨c, hc⟩ := h2
    rcases Nat.lt_or_ge c 2 with hc2 | hc2
    · interval_cases c
      · subst hc; simp at h; omega
      · omega
    · exfalso; have : n / 2 * c ≥ n / 2 * 2 := Nat.mul_le_mul_left _ hc2; omega
  · intro h
    have h2u : ¬ 2 ∣ u := fun h2 => by
      have hc := Nat.Coprime.coprime_dvd_left h2 hu
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).1 hc ⟨y, by omega⟩
    have hodd : u % 2 = 1 := by omega
    obtain ⟨k, hk⟩ : ∃ k, u = 2 * k + 1 := ⟨u / 2, by omega⟩
    have : u * y = k * n + y := by rw [hk]; nlinarith
    rw [this, Nat.mul_comm k n, Nat.mul_add_mod]
    rw [Nat.mod_eq_of_lt hy]; exact h

/-- **satisfiability of τ sees only the Aut(ℤ/n)-type of D_n(P)** -/
theorem sat_unit_invariant {P P' : ℕ → ℕ → Prop} [DecidableRel P] [DecidableRel P']
    {n u : ℕ} (hn : 0 < n) (hu : Nat.Coprime u n)
    (hD : ∀ x, Dpt P' n x ↔ uImg n u (Dpt P n) x) :
    (∃ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) ∧ evalP P n ρ tauF = n) ↔
      (∃ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) ∧ evalP P' n ρ tauF = n) := by
  rw [tau_sat_iff_D hn, tau_sat_iff_D hn]
  constructor
  · rintro ⟨y, hy, hne⟩
    exact ⟨u * y % n, (hD _).2 ⟨y, hy, rfl⟩, fun h => hne ((liar_unit hu hy.2.1).1 h)⟩
  · rintro ⟨x, hx, hne⟩
    obtain ⟨y, hy, rfl⟩ := (hD x).1 hx
    exact ⟨y, hy, fun h => hne ((liar_unit hu hy.2.1).2 h)⟩

end Barrier
