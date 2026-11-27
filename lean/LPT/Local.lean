import LPT.Satisfy

/-!
# Local–global reading of the exact criterion

Let D = Dₙ(P) ⊆ (0, n) be the set of **designated points**: the liar n/2, and both members of
every same-parity antidiagonal pair (x, n − x) marked by P.  View (0, n) as the non-zero
elements of the cyclic group ℤ/n.

* **Validity is local** (`taut_iff_local`): Mₙ(P) has a tautology iff for every prime p ∣ n,
  D meets the subgroup of order p (the non-zero multiples of n/p).  The subgroups of prime
  order are the atoms of the subgroup lattice of ℤ/n; there is one condition per prime
  divisor.  For p = 2 the atom is {n/2}, the liar, which is always designated.
* **Satisfiability is global** (`tau_sat_iff_D`): τ is satisfiable iff D contains a point
  other than the liar.
* **Goldbach points are units** (`goldbach_point_coprime`): if x < n − x are both prime then
  gcd(x, n) = 1, so x generates all of ℤ/n: Goldbach points sit at the top of the subgroup
  lattice, while validity looks only at its atoms.

This is the logical counterpart of the Hardy–Littlewood picture: the singular series is a
product of local factors over p ∣ n, and the actual count r(n) is the global question.
-/

namespace Barrier
open Karpenko

variable (P : ℕ → ℕ → Prop) [DecidableRel P]

/-- designated points: the liar, and both members of marked same-parity pairs -/
def Dpt (n x : ℕ) : Prop :=
  0 < x ∧ x < n ∧ (2 * x = n ∨ (x < n - x ∧ x % 2 = (n - x) % 2 ∧ P x (n - x)) ∨
    (n - x < x ∧ (n - x) % 2 = x % 2 ∧ P (n - x) x))

variable {P}

/-- **Validity is local**: one condition per prime divisor p of n — D must meet the
subgroup of order p of ℤ/n. -/
theorem taut_iff_local (n : ℕ) (hn : 0 < n) :
    (∃ φ, TautP P n φ) ↔ ∀ p, p.Prime → p ∣ n → ∃ x, Dpt P n x ∧ n / p ∣ x := by
  rw [taut_iff_marked P n hn]
  constructor
  · intro h p hp hpn
    rcases hp.eq_two_or_odd' with rfl | hodd
    · -- the atom of order 2 is the liar
      have h2 : 2 * (n / 2) = n := Nat.mul_div_cancel' hpn
      exact ⟨n / 2, ⟨by omega, by omega, Or.inl h2⟩, dvd_refl _⟩
    · have hg : n / p ∣ n := Nat.div_dvd_of_dvd hpn
      have hgl : n / p < n := Nat.div_lt_self hn hp.one_lt
      have hq : n / (n / p) = p := Nat.div_div_self hpn hn.ne'
      obtain ⟨x, hx0, hxl, hgx, hpar, hP⟩ := h (n / p) hg hgl (by rw [hq]; exact hodd)
      exact ⟨x, ⟨hx0, by omega, Or.inr (Or.inl ⟨hxl, hpar, hP⟩)⟩, hgx⟩
  · intro h g hg hgl hodd
    have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hg hn
    set k := n / g with hk
    have hnk : n = g * k := (Nat.mul_div_cancel' hg).symm
    have hk1 : k ≠ 1 := by intro h1; rw [h1, mul_one] at hnk; omega
    have hp := Nat.minFac_prime hk1
    set p := k.minFac
    have hpk : p ∣ k := Nat.minFac_dvd k
    have hpn : p ∣ n := hnk ▸ Dvd.dvd.mul_left hpk g
    obtain ⟨c, hc⟩ := hpk
    have hnp : n / p = g * c := by
      rw [hnk, hc, show g * (p * c) = p * (g * c) by ring, Nat.mul_div_cancel_left _ hp.pos]
    obtain ⟨x, ⟨hx0, hxn, hD⟩, hdx⟩ := h p hp hpn
    have hgx : g ∣ x := by rw [hnp] at hdx; exact Dvd.dvd.trans (Dvd.intro c rfl) hdx
    rcases hD with hliar | ⟨hxl, hpar, hP⟩ | ⟨hxl, hpar, hP⟩
    · -- the liar is never a multiple of g when n/g is odd
      exfalso
      obtain ⟨t, ht⟩ := hgx
      have : g * k = g * (2 * t) := by rw [← hnk, ← hliar, ht]; ring
      have hk2 : k = 2 * t := Nat.eq_of_mul_eq_mul_left hg0 this
      obtain ⟨s, hs⟩ := hodd
      omega
    · exact ⟨x, hx0, hxl, hgx, hpar, hP⟩
    · refine ⟨n - x, by omega, by omega, Nat.dvd_sub hg hgx, ?_, ?_⟩
      · rw [show n - (n - x) = x by omega]; exact hpar
      · rw [show n - (n - x) = x by omega]; exact hP

/-- **Satisfiability is global**: τ is satisfiable iff D contains a non-liar point. -/
theorem tau_sat_iff_D {n : ℕ} (hn : 0 < n) :
    (∃ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) ∧ evalP P n ρ tauF = n) ↔ ∃ x, Dpt P n x ∧ 2 * x ≠ n := by
  rw [tau_sat_iff hn]
  constructor
  · rintro ⟨v, hv0, hvl, hpar, hP⟩
    exact ⟨v, ⟨hv0, by omega, Or.inr (Or.inl ⟨hvl, hpar, hP⟩)⟩, by omega⟩
  · rintro ⟨x, ⟨hx0, hxn, hD⟩, hne⟩
    rcases hD with h | ⟨hxl, hpar, hP⟩ | ⟨hxl, hpar, hP⟩
    · exact absurd h hne
    · exact ⟨x, hx0, hxl, hpar, hP⟩
    · refine ⟨n - x, by omega, by omega, ?_, ?_⟩
      · rw [show n - (n - x) = x by omega]; exact hpar
      · rw [show n - (n - x) = x by omega]; exact hP

/-- **Goldbach points are units of ℤ/n**: they generate the whole group. -/
theorem goldbach_point_coprime {n x : ℕ} (hx : x.Prime) (hy : (n - x).Prime) (hxl : x < n - x) :
    Nat.Coprime x n := by
  rw [hx.coprime_iff_not_dvd]
  intro hxn
  have hxy : x ∣ n - x := Nat.dvd_sub hxn (dvd_refl x)
  rcases (Nat.dvd_prime hy).1 hxy with h | h
  · exact hx.one_lt.ne' h
  · omega

/-- for the Goldbach predicate, D never meets an atom of odd prime order: a designated
non-liar point is coprime to n, while a non-zero multiple of n/p with p < n is not. -/
theorem goldbach_atom_free {n p x : ℕ} (_hp : p.Prime) (hpn : p ∣ n) (hpl : p < n)
    (hD : Dpt (fun a b : ℕ => a.Prime ∧ b.Prime) n x) (hdx : n / p ∣ x) : 2 * x = n := by
  obtain ⟨hx0, hxn, hD⟩ := hD
  rcases hD with h | ⟨hxl, -, hP⟩ | ⟨hxl, -, hP⟩
  · exact h
  all_goals exfalso
  all_goals
    have hq : 1 < n / p := by
      rw [Nat.lt_div_iff_mul_lt' hpn]; omega
  · have hc := goldbach_point_coprime hP.1 hP.2 hxl
    have : n / p ∣ Nat.gcd x n := Nat.dvd_gcd hdx (Nat.div_dvd_of_dvd hpn)
    rw [hc] at this; exact absurd (Nat.le_of_dvd one_pos this) (by omega)
  · have hP' : (n - x).Prime ∧ (n - (n - x)).Prime := by
      rw [show n - (n - x) = x by omega]; exact hP
    have hc := goldbach_point_coprime hP'.1 hP'.2 (by omega)
    have hdx' : n / p ∣ n - x := Nat.dvd_sub (Nat.div_dvd_of_dvd hpn) hdx
    have : n / p ∣ Nat.gcd (n - x) n := Nat.dvd_gcd hdx' (Nat.div_dvd_of_dvd hpn)
    rw [hc] at this; exact absurd (Nat.le_of_dvd one_pos this) (by omega)

end Barrier
