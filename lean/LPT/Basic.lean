import Mathlib

/-!
# Linear Periodization Theory (A. Mos, 2013) — Lean 4 formalization

Scope: the arithmetic core that the Goldbach argument (§§7, 8, 10) actually uses.
The geometric vocabulary (strips, juxtaposition, progress, ...) is modelled only as far
as it is needed to state the claims precisely.

Summary of what is proved here (no `sorry` anywhere):

* `oval_psi4`          §8.2   ⟨Ψ₄(K,x)⟩ = ⟨K⟩·⟨x⟩
* `diereme_iff`        §8.3   h is a diereme of Ψ₄  ↔  2h+1 is prime
* `dieremes_unbounded` §8.18–8.21  there is no last diereme (true; proved via Euclid,
                                   not via the text's "dieremic potential" argument)
* `goldbach_iff_not_reversible`  §10  Goldbach ↔ Ψ₄ is not reversible (ladders H₁ and H₂)
* `twin_iff`           §8.22  twin prime conjecture ↔ infinitely many twin dieremes
* `potential_difference`, `text_8_20_claim_false`  §8.20 contains a sign error
* `adversarial_sieve_kills_all`  the "dieremic potential" (p-1)/p per prime cannot by
                                 itself imply that survivors exist

What is NOT proved — because it is exactly an open problem — is `Claim_8_23` (§8.23,
non-reversibility of Ψ₄) and `TwinPrimeConjecture`; they appear only as `Prop`s.
-/

namespace LPT

/-! ## §8  The odd function Ψ₄ -/

/-- Ψ₄(K, x) = K·(2x+1) + x  (§8). -/
def psi4 (K x : ℕ) : ℕ := K * (2 * x + 1) + x

/-- The odd value assigned to position h, ⟨h⟩ = 2h + 1  (§8.2). -/
def oval (h : ℕ) : ℕ := 2 * h + 1

/-- §8.2: ⟨Ψ₄⟩ = ⟨K⟩·⟨x⟩. -/
theorem oval_psi4 (K x : ℕ) : oval (psi4 K x) = oval K * oval x := by
  unfold oval psi4; ring

/-- §4, §5.4: position h is a *matheme* iff some periodic point Ψ₄(K,x), K,x ≥ 1,
lies on the horizontal h. -/
def Matheme (h : ℕ) : Prop := ∃ K x, 1 ≤ K ∧ 1 ≤ x ∧ psi4 K x = h

/-- A *diereme* is a position h ≥ 1 that is not a matheme. -/
def Diereme (h : ℕ) : Prop := 1 ≤ h ∧ ¬ Matheme h

theorem not_matheme_of_prime {h : ℕ} (hp : (2 * h + 1).Prime) : ¬ Matheme h := by
  rintro ⟨K, x, hK, hx, rfl⟩
  have e : 2 * psi4 K x + 1 = (2 * K + 1) * (2 * x + 1) := by unfold psi4; ring
  rw [e] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega

theorem matheme_of_not_prime {h : ℕ} (hh : 1 ≤ h) (hp : ¬ (2 * h + 1).Prime) :
    Matheme h := by
  have hn1 : 2 * h + 1 ≠ 1 := by omega
  have hpr := Nat.minFac_prime hn1
  have hpq := Nat.mul_div_cancel' (Nat.minFac_dvd (2 * h + 1))
  generalize (2 * h + 1).minFac = p at hpr hpq
  generalize (2 * h + 1) / p = q at hpq
  have hodd : Odd (p * q) := by rw [hpq]; exact ⟨h, rfl⟩
  obtain ⟨⟨K, hK⟩, ⟨x, hx⟩⟩ := Nat.odd_mul.mp hodd
  refine ⟨K, x, ?_, ?_, ?_⟩
  · have := hpr.two_le; omega
  · by_contra hx0
    have hx0' : x = 0 := by omega
    apply hp
    have hpe : p = 2 * h + 1 := by
      rw [hx, hx0'] at hpq; simpa using hpq
    rw [← hpe]; exact hpr
  · have e2 : 2 * psi4 K x + 1 = (2 * K + 1) * (2 * x + 1) := by unfold psi4; ring
    rw [← hK, ← hx, hpq] at e2
    omega

/-- **§8.3** — the dieremes of Ψ₄ carry exactly the odd primes. -/
theorem diereme_iff (h : ℕ) : Diereme h ↔ 1 ≤ h ∧ (2 * h + 1).Prime := by
  constructor
  · rintro ⟨hh, hm⟩
    refine ⟨hh, ?_⟩
    by_contra hp
    exact hm (matheme_of_not_prime hh hp)
  · rintro ⟨hh, hp⟩
    exact ⟨hh, not_matheme_of_prime hp⟩

/-- **§8.18–8.21** — there is no last diereme (equivalently: no last prime).
True, but proved here by Euclid's theorem; the text's argument via "dieremic
potential" is not a proof (see `adversarial_sieve_kills_all`). -/
theorem dieremes_unbounded (N : ℕ) : ∃ h, N < h ∧ Diereme h := by
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (2 * N + 3)
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨h, rfl⟩ := hodd
  exact ⟨h, by omega, (diereme_iff h).mpr ⟨by omega, hp⟩⟩

/-! ## §7, §10  Reversibility and Goldbach -/

/-- Ladder H₁ (2n = 4h+4): G = [1,h] is juxtaposed with R = [2h, h+1], i.e. position i
is paired with 2h+1−i.  Position i of G⁺ is a diereme iff both partners are dieremes
(a matheme needs only one periodic point on the horizontal, §4). -/
def GplusDiereme₁ (h i : ℕ) : Prop := 1 ≤ i ∧ i ≤ h ∧ Diereme i ∧ Diereme (2 * h + 1 - i)

/-- Ladder H₂ (2n = 4h+2): position i is paired with 2h−i (§10, last paragraph). -/
def GplusDiereme₂ (h i : ℕ) : Prop := 1 ≤ i ∧ i ≤ h ∧ Diereme i ∧ Diereme (2 * h - i)

/-- §7: G⁺ is a pure matheme interval. -/
def Reversible₁ (h : ℕ) : Prop := ∀ i, ¬ GplusDiereme₁ h i
def Reversible₂ (h : ℕ) : Prop := ∀ i, ¬ GplusDiereme₂ h i

/-- §8.23: "the odd periodic function Ψ₄ is not reversible" (ladder H₁).
This is the central claim of the text; it is stated, not proved. -/
def Claim_8_23 : Prop := ¬ ∃ h, 1 ≤ h ∧ Reversible₁ h

/-- §10 (ladder H₂), justified in the text only by "a slight modification of the rebound". -/
def Claim_10_H2 : Prop := ¬ ∃ h, 1 ≤ h ∧ Reversible₂ h

def Goldbach : Prop :=
  ∀ n : ℕ, 2 < n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

lemma ladder₁_of_primes {h p q : ℕ} (hh : 1 ≤ h) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (hs : p + q = 4 * h + 4) : ∃ i, GplusDiereme₁ h i := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  rcases hp.eq_two_or_odd with hp' | hp' <;> rcases hq.eq_two_or_odd with hq' | hq'
  · omega
  · omega
  · omega
  · refine ⟨p / 2, by omega, by omega,
      (diereme_iff _).mpr ⟨by omega, ?_⟩, (diereme_iff _).mpr ⟨by omega, ?_⟩⟩
    · rw [show 2 * (p / 2) + 1 = p by omega]; exact hp
    · rw [show 2 * (2 * h + 1 - p / 2) + 1 = q by omega]; exact hq

lemma ladder₂_of_primes {h p q : ℕ} (hh : 1 ≤ h) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (hs : p + q = 4 * h + 2) : ∃ i, GplusDiereme₂ h i := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  rcases hp.eq_two_or_odd with hp' | hp' <;> rcases hq.eq_two_or_odd with hq' | hq'
  · omega
  · omega
  · omega
  · refine ⟨p / 2, by omega, by omega,
      (diereme_iff _).mpr ⟨by omega, ?_⟩, (diereme_iff _).mpr ⟨by omega, ?_⟩⟩
    · rw [show 2 * (p / 2) + 1 = p by omega]; exact hp
    · rw [show 2 * (2 * h - p / 2) + 1 = q by omega]; exact hq

theorem not_reversible_of_goldbach (hG : Goldbach) : Claim_8_23 ∧ Claim_10_H2 := by
  constructor
  · rintro ⟨h, hh, hrev⟩
    obtain ⟨p, q, hp, hq, hs⟩ := hG (4 * h + 4) (by omega) ⟨2 * h + 2, by ring⟩
    rcases le_total p q with hpq | hqp
    · obtain ⟨i, hi⟩ := ladder₁_of_primes hh hp hq hpq hs
      exact hrev i hi
    · obtain ⟨i, hi⟩ := ladder₁_of_primes (h := h) hh hq hp hqp (by omega)
      exact hrev i hi
  · rintro ⟨h, hh, hrev⟩
    obtain ⟨p, q, hp, hq, hs⟩ := hG (4 * h + 2) (by omega) ⟨2 * h + 1, by ring⟩
    rcases le_total p q with hpq | hqp
    · obtain ⟨i, hi⟩ := ladder₂_of_primes hh hp hq hpq hs
      exact hrev i hi
    · obtain ⟨i, hi⟩ := ladder₂_of_primes (h := h) hh hq hp hqp (by omega)
      exact hrev i hi

theorem goldbach_of_not_reversible (h₁ : Claim_8_23) (h₂ : Claim_10_H2) : Goldbach := by
  intro n hn heven
  obtain ⟨m, rfl⟩ := heven
  by_cases h4 : m = 2
  · exact ⟨2, 2, Nat.prime_two, Nat.prime_two, by omega⟩
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- 2n = 4k ≡ 0 (mod 4): ladder H₁ with h = k − 1
    have hex : ∃ i, GplusDiereme₁ (k - 1) i := by
      by_contra hc
      exact h₁ ⟨k - 1, by omega, fun i hi => hc ⟨i, hi⟩⟩
    obtain ⟨i, hi1, hih, hdi, hdj⟩ := hex
    rw [diereme_iff] at hdi hdj
    exact ⟨2 * i + 1, 2 * (2 * (k - 1) + 1 - i) + 1, hdi.2, hdj.2, by omega⟩
  · -- 2n = 4k+2: ladder H₂ with h = k
    have hex : ∃ i, GplusDiereme₂ k i := by
      by_contra hc
      exact h₂ ⟨k, by omega, fun i hi => hc ⟨i, hi⟩⟩
    obtain ⟨i, hi1, hih, hdi, hdj⟩ := hex
    rw [diereme_iff] at hdi hdj
    exact ⟨2 * i + 1, 2 * (2 * k - i) + 1, hdi.2, hdj.2, by omega⟩

/-- **§10** — the reduction in the text is correct: Goldbach's conjecture is *equivalent*
to the non-reversibility of Ψ₄ (both ladders).  Hence §8.23 carries the entire weight of
the conjecture; nothing has been gained or lost by the translation. -/
theorem goldbach_iff_not_reversible : Goldbach ↔ Claim_8_23 ∧ Claim_10_H2 :=
  ⟨not_reversible_of_goldbach, fun h => goldbach_of_not_reversible h.1 h.2⟩

/-! ## §8.22  Twin primes -/

def TwinPrimeConjecture : Prop := ∀ N, ∃ p, N < p ∧ p.Prime ∧ (p + 2).Prime

/-- §8.22: "the last twin diereme does not exist". -/
def TwinDieremes : Prop := ∀ N, ∃ h, N < h ∧ Diereme h ∧ Diereme (h + 1)

theorem twin_iff : TwinPrimeConjecture ↔ TwinDieremes := by
  constructor
  · intro H N
    obtain ⟨p, hNp, hp, hp2⟩ := H (2 * N + 2)
    rcases hp.eq_two_or_odd with h2 | hodd
    · omega
    · refine ⟨p / 2, by omega, (diereme_iff _).mpr ⟨by omega, ?_⟩,
        (diereme_iff _).mpr ⟨by omega, ?_⟩⟩
      · rw [show 2 * (p / 2) + 1 = p by omega]; exact hp
      · rw [show 2 * (p / 2 + 1) + 1 = p + 2 by omega]; exact hp2
  · intro H N
    obtain ⟨h, hNh, hd1, hd2⟩ := H N
    rw [diereme_iff] at hd1 hd2
    refine ⟨2 * h + 1, by omega, hd1.2, ?_⟩
    rw [show 2 * h + 1 + 2 = 2 * (h + 1) + 1 by ring]; exact hd2.2

/-! ## §8.20  "Dieremic potential" -/

/-- The actual difference of the two potentials in §8.20 (with L = p·q). -/
theorem potential_difference (p q : ℚ) :
    q * (p - 1) / (p * q) - p * (q - 1) / (p * q) = (p - q) / (p * q) := by
  rw [← sub_div]; congr 1; ring

/-- The equation printed in §8.20, `(V_d)_{k-1} − (V_d)_k = (p_{k+1} − p_k)/L`, is false:
the sign is reversed.  (The verbal conclusion "the potential increases" happens to be right,
because the true difference is negative.) -/
theorem text_8_20_claim_false (p q : ℚ) (hp : 0 < p) (hpq : p < q) :
    q * (p - 1) / (p * q) - p * (q - 1) / (p * q) ≠ (q - p) / (p * q) := by
  rw [potential_difference]
  intro h
  have hq : 0 < q := lt_trans hp hpq
  have hc : p * q ≠ 0 := mul_ne_zero hp.ne' hq.ne'
  rw [div_left_inj₀ hc] at h
  linarith

/-- Why "dieremic potential" cannot carry §§8.20–8.23: remove, for *every* prime p, the single
residue class h ≡ p − 1 (mod p).  Each prime then has exactly the same local potential
(p−1)/p as a strip of Ψ₄, yet **every** position h ≥ 1 is removed.  Whether anything survives
depends on *which* classes are removed and *where* the removal starts — information the
potential argument discards. -/
theorem adversarial_sieve_kills_all (h : ℕ) (hh : 1 ≤ h) :
    ∃ p, p.Prime ∧ p ≤ h + 1 ∧ h % p = p - 1 := by
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (show h + 1 ≠ 1 by omega)
  refine ⟨p, hp, Nat.le_of_dvd (by omega) hdvd, ?_⟩
  have hp2 := hp.two_le
  obtain ⟨c, hc⟩ := hdvd
  rcases c with _ | c
  · omega
  · rw [mul_add_one] at hc
    have e : h = (p - 1) + p * c := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

end LPT
