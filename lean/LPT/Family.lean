import LPT.Trans

/-!
# Gorbatov's contradiction graph of the family {M_n(G)}

Normalise the table of M_n by x ↦ x/n.  Rows n₁ < n₂ *conflict* if at some common normalised
point (a/g, b/g), g = gcd(n₁, n₂), the normalised values differ.

* `impE_scale_gen`: M_{s·m}(∅) restricted to multiples of s is M_m(∅) scaled — so the ∅-family
  is conflict-free.
* `conflict_iff`: for 0 < n₁ < n₂, the Goldbach tables conflict iff n₁ ∣ n₂ and n₁ has a
  designated (Goldbach) pair.  Hence the chromatic number of the contradiction graph is the
  length of the longest divisibility chain of such n (a comparability graph).
-/

namespace Barrier
open Karpenko

lemma impE_scale_gen {s m x y : ℕ} (hs : 0 < s) (hx : x ≤ m) (hy : y ≤ m) :
    impP PE (s * m) (s * x) (s * y) = s * impP PE m x y := by
  have e1 : (0 < s * x) ↔ 0 < x := by constructor <;> intro h <;> [exact Nat.pos_of_mul_pos_left h; exact Nat.mul_pos hs h]
  have e2 : s * x < s * y ↔ x < y := Nat.mul_lt_mul_left hs
  have e3 : s * y < s * m ↔ y < m := Nat.mul_lt_mul_left hs
  have e4 : s * x + s * y < s * m ↔ x + y < m := by rw [← mul_add]; exact Nat.mul_lt_mul_left hs
  have e5 : s * x + s * y = s * m ↔ x + y = m := by
    rw [← mul_add]; exact Nat.mul_left_cancel_iff hs
  have e6 : s * x = s * y ↔ x = y := Nat.mul_left_cancel_iff hs
  have e7 : s * x ≤ s * y ↔ x ≤ y := Nat.mul_le_mul_left_iff hs
  have e8 : s * m - s * x + s * y = s * (m - x + y) := by
    rw [mul_add, Nat.mul_sub]
  unfold impP PE
  simp only [e1, e2, e3, e4, e5, e6, e7, and_false, if_false]
  split_ifs <;> first | rfl | omega | (rw [e8])

/-- conflict of two rows of the normalised family -/
def Conflict (n₁ n₂ : ℕ) : Prop :=
  ∃ a b, a ≤ Nat.gcd n₁ n₂ ∧ b ≤ Nat.gcd n₁ n₂ ∧
    impP PG n₁ (a * (n₁ / Nat.gcd n₁ n₂)) (b * (n₁ / Nat.gcd n₁ n₂)) * n₂ ≠
      impP PG n₂ (a * (n₂ / Nat.gcd n₁ n₂)) (b * (n₂ / Nat.gcd n₁ n₂)) * n₁

/-- a marked point at a scaled position forces the scale to be 1 -/
lemma mark_scale {s a b : ℕ} (hab : 0 < a * s ∧ a * s < b * s)
    (hp : (a * s).Prime ∧ (b * s).Prime) : s = 1 := by
  by_contra hs
  have h1 : a = 1 := by
    rcases Nat.prime_mul_iff.mp hp.1 with ⟨_, h⟩ | ⟨_, h⟩
    · exact absurd h hs
    · exact h
  have h2 : b = 1 := by
    rcases Nat.prime_mul_iff.mp hp.2 with ⟨_, h⟩ | ⟨_, h⟩
    · exact absurd h hs
    · exact h
  subst h1; subst h2; omega


/-- value of a scaled point in M_{s·g}(G): either the scaled ∅-value, or a designated pair -/
lemma scaled_value {s g a b : ℕ} (hs : 0 < s) (ha : a ≤ g) (hb : b ≤ g) :
    impP PG (s * g) (a * s) (b * s) = s * impP PE g a b ∨
      (0 < a * s ∧ a * s < b * s ∧ a * s + b * s = s * g ∧ (a * s) % 2 = (b * s) % 2 ∧
        PG (a * s) (b * s) ∧ impP PG (s * g) (a * s) (b * s) = s * g) := by
  rcases impP_cases (P := PG) (s * g) (a * s) (b * s) with h | ⟨h1, h2, h3, h4, h5, h6, h7, -⟩
  · left; rw [h, mul_comm a, mul_comm b]; exact impE_scale_gen hs ha hb
  · right; exact ⟨h1, h2, h4, h5, h6, h7⟩

/-- **the edges of Gorbatov's contradiction graph of the Goldbach family** -/
theorem conflict_iff {n₁ n₂ : ℕ} (h0 : 0 < n₁) (h12 : n₁ < n₂) :
    Conflict n₁ n₂ ↔ n₁ ∣ n₂ ∧ ∃ x, Mark n₁ x := by
  set g := Nat.gcd n₁ n₂ with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ h0
  have hgn1 : g ∣ n₁ := Nat.gcd_dvd_left _ _
  have hgn2 : g ∣ n₂ := Nat.gcd_dvd_right _ _
  set s₁ := n₁ / g with hs₁
  set s₂ := n₂ / g with hs₂
  have e1 : n₁ = s₁ * g := (Nat.div_mul_cancel hgn1).symm
  have e2 : n₂ = s₂ * g := (Nat.div_mul_cancel hgn2).symm
  have hs1 : 0 < s₁ := Nat.div_pos (Nat.le_of_dvd h0 hgn1) hg0
  have hs2 : 0 < s₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hgn2) hg0
  constructor
  · rintro ⟨a, b, ha, hb, hne⟩
    simp only [← hg] at ha hb hne
    simp only [← hs₁, ← hs₂] at hne
    have v1 := scaled_value (s := s₁) hs1 ha hb
    have v2 := scaled_value (s := s₂) hs2 ha hb
    rw [← e1] at v1; rw [← e2] at v2
    have hle : g ≤ n₁ := Nat.le_of_dvd h0 hgn1
    rcases v2 with v2 | ⟨k0, k1, -, -, k4, -⟩
    · rcases v1 with v1 | ⟨m0, m1, m2, m3, m4, -⟩
      · exfalso; apply hne; rw [v1, v2, e1, e2]; ring
      · have hs := mark_scale ⟨m0, m1⟩ m4
        rw [hs, one_mul] at e1
        simp only [hs, mul_one, one_mul] at m0 m1 m2 m3 m4
        refine ⟨by rw [e1]; exact hgn2, a, m0, ?_, ?_, ?_⟩
        · omega
        · rw [show n₁ - a = b by omega]; exact m3
        · rw [show n₁ - a = b by omega]; exact m4
    · exfalso
      have := mark_scale ⟨k0, k1⟩ k4
      rw [this, one_mul] at e2; omega
  · rintro ⟨hd, x, hx0, hxl, hpar, hP⟩
    have hgeq : g = n₁ := Nat.gcd_eq_left hd
    have hs1' : s₁ = 1 := by rw [hs₁, hgeq, Nat.div_self h0]
    have hs2' : 2 ≤ s₂ := by
      by_contra h; have : s₂ = 1 := by omega
      rw [this, one_mul, hgeq] at e2; omega
    refine ⟨x, n₁ - x, by omega, by omega, ?_⟩
    rw [← hs₁, ← hs₂, hs1', mul_one, mul_one]
    have lhs : impP PG n₁ x (n₁ - x) = n₁ := by
      unfold impP; rw [if_pos ⟨hx0, hxl, by omega⟩, if_neg (by omega), if_pos (by omega),
        if_pos ⟨hpar, hP⟩]
    have rhs : impP PG n₂ (x * s₂) ((n₁ - x) * s₂) = s₂ * x := by
      have hn2 : n₂ = s₂ * n₁ := by rw [e2, hgeq]
      rcases scaled_value (s := s₂) (g := n₁) hs2 (a := x) (b := n₁ - x) (by omega) (by omega)
        with v | ⟨k0, k1, -, -, k4, -⟩
      · rw [hn2, v]
        congr 1; unfold impP PE
        rw [if_pos ⟨hx0, hxl, by omega⟩, if_neg (by omega), if_pos (by omega)]; simp
      · exfalso; have := mark_scale ⟨k0, k1⟩ k4; omega
    rw [lhs, rhs]
    intro h
    have hn2 : n₂ = s₂ * n₁ := by rw [e2, hgeq]
    have : n₂ = s₂ * x := by
      have h' : n₁ * n₂ = n₁ * (s₂ * x) := by rw [h]; ring
      exact Nat.eq_of_mul_eq_mul_left h0 h'
    rw [hn2] at this
    have : s₂ * n₁ > s₂ * x := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega

end Barrier
