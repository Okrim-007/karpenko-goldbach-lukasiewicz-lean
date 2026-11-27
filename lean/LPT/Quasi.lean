import LPT.SubEq

/-!
# Quasiprimality and tautologies

The ternary discriminator is t(x, y, z) = z if x = y, else x.  By Pixley's theorem a finite
algebra is quasiprimal iff t is a term operation; for quasiprimal algebras the clone is
described by internal isomorphisms (Finn's theorem is the Łukasiewicz instance).

* `pres_theta`: if v does not reach n, then T = Sg({v}) avoids 0 and n, and every term operation
  preserves θ = {(0,0), (n,n)} ∪ T × T (a congruence of the subalgebra T ∪ {0, n}).
* `not_quasi_of_no_taut`: **if Mₙ(P) has no tautology, the discriminator is not a term
  operation**, i.e. Mₙ(P) is not quasiprimal.

For the Goldbach predicate (n ≥ 1): quasiprimal ⇒ n is a power of 2.  Numerically
(`numeric/disc_local.py`) the converse holds locally for n = 4, 8.
-/

namespace Barrier
open Karpenko

variable {P : ℕ → ℕ → Prop} [DecidableRel P]

/-- the discriminator as a property of a formula in variables 0, 1, 2 -/
def IsDisc (P : ℕ → ℕ → Prop) [DecidableRel P] (n : ℕ) (φ : Fm) : Prop :=
  ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) → evalP P n ρ φ = if ρ 0 = ρ 1 then ρ 2 else ρ 0

lemma imp_n_left {n u : ℕ} (hu : u < n) : impP P n n u = u := by
  unfold impP; split_ifs <;> omega

lemma imp_zero_right {n u : ℕ} (hu0 : 0 < u) (hu : u ≤ n) : impP P n u 0 = n - u := by
  unfold impP; split_ifs <;> omega

/-- the relation θ -/
def Theta (P : ℕ → ℕ → Prop) [DecidableRel P] (n v x y : ℕ) : Prop :=
  (x = 0 ∧ y = 0) ∨ (x = n ∧ y = n) ∨ (Gen P n v x ∧ Gen P n v y)

section
variable {n v : ℕ} (hv : v ≤ n) (hnr : ¬ Reaches P n v)
include hv hnr

lemma gen_ne_n {x : ℕ} (hx : Gen P n v x) : x ≠ n := by
  rintro rfl; exact hnr hx

lemma gen_ne_zero {x : ℕ} (hx : Gen P n v x) : x ≠ 0 := by
  rintro rfl
  have := gen_imp hx hx
  rw [impP_zero_left] at this
  exact hnr this

lemma gen_le {x : ℕ} (hx : Gen P n v x) : x ≤ n := by
  obtain ⟨φ, rfl⟩ := hx; exact evalP_le P (fun _ => hv) φ

lemma theta_neg {x y : ℕ} (h : Theta P n v x y) : Theta P n v (n - x) (n - y) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hx, hy⟩
  · right; left; omega
  · left; omega
  · right; right; exact ⟨gen_neg hx, gen_neg hy⟩

lemma theta_imp {x y x' y' : ℕ} (h : Theta P n v x y) (h' : Theta P n v x' y') :
    Theta P n v (impP P n x x') (impP P n y y') := by
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso; apply hnr; exact ⟨.var 0, by simp [evalP]; omega⟩
    · exact h0
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hx, hy⟩
  · rw [h1, h2, impP_zero_left, impP_zero_left]; right; left; exact ⟨rfl, rfl⟩
  · rw [h1, h2]
    rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨hx', hy'⟩
    · rw [h3, h4, imp_n_left hn0]; left; exact ⟨rfl, rfl⟩
    · rw [h3, h4, impP_n_right P le_rfl]; right; left; exact ⟨rfl, rfl⟩
    · right; right
      rw [imp_n_left (lt_of_le_of_ne (gen_le hv hnr hx') (gen_ne_n hv hnr hx')),
        imp_n_left (lt_of_le_of_ne (gen_le hv hnr hy') (gen_ne_n hv hnr hy'))]
      exact ⟨hx', hy'⟩
  · rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨hx', hy'⟩
    · rw [h3, h4]; right; right
      rw [imp_zero_right (Nat.pos_of_ne_zero (gen_ne_zero hv hnr hx)) (gen_le hv hnr hx),
        imp_zero_right (Nat.pos_of_ne_zero (gen_ne_zero hv hnr hy)) (gen_le hv hnr hy)]
      exact ⟨gen_neg hx, gen_neg hy⟩
    · rw [h3, h4, impP_n_right P (gen_le hv hnr hx), impP_n_right P (gen_le hv hnr hy)]
      right; left; exact ⟨rfl, rfl⟩
    · right; right; exact ⟨gen_imp hx hx', gen_imp hy hy'⟩

/-- every term operation preserves θ -/
theorem pres_theta {ρ ρ' : ℕ → ℕ} (hR : ∀ i, Theta P n v (ρ i) (ρ' i)) (φ : Fm) :
    Theta P n v (evalP P n ρ φ) (evalP P n ρ' φ) := by
  induction φ with
  | var i => exact hR i
  | neg a ih => exact theta_neg hv hnr ih
  | imp a b iha ihb => exact theta_imp hv hnr iha ihb

end

/-- **no tautology ⇒ not quasiprimal**: the discriminator is not a term operation -/
theorem not_quasi_of_no_taut {n : ℕ} (hn : 0 < n) (hT : ¬ ∃ φ, TautP P n φ) (φ : Fm) :
    ¬ IsDisc P n φ := by
  intro hD
  rw [taut_iff_reaches P n] at hT
  simp only [not_forall] at hT
  obtain ⟨v, hv, hnr⟩ := hT
  have hv0 : v ≠ 0 := gen_ne_zero hv hnr (gen_self n v)
  have hvn : v ≠ n := gen_ne_n hv hnr (gen_self n v)
  -- v is not the liar (the liar reaches n)
  have hvl : v ≠ n - v := by
    intro h
    apply hnr
    have := gen_imp (P := P) (gen_self n v) (gen_self n v)
    have e : impP P n v v = n := by unfold impP; split_ifs <;> omega
    rwa [e] at this
  let ρ : ℕ → ℕ := fun i => if i = 2 then 0 else v
  let ρ' : ℕ → ℕ := fun i => if i = 2 then 0 else if i = 0 then v else n - v
  have hR : ∀ i, Theta P n v (ρ i) (ρ' i) := by
    intro i
    by_cases h2 : i = 2
    · left; simp [ρ, ρ', h2]
    · right; right
      refine ⟨by simp only [ρ, if_neg h2]; exact gen_self n v, ?_⟩
      simp only [ρ', if_neg h2]
      split_ifs
      · exact gen_self n v
      · exact gen_neg (gen_self n v)
  have hθ := pres_theta hv hnr hR φ
  have e1 : evalP P n ρ φ = 0 := by
    rw [hD ρ (fun i => by simp only [ρ]; split_ifs <;> omega)]; simp [ρ]
  have e2 : evalP P n ρ' φ = v := by
    rw [hD ρ' (fun i => by simp only [ρ']; split_ifs <;> omega)]; simp [ρ', hvl]
  rw [e1, e2] at hθ
  rcases hθ with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact hv0 h
  · omega
  · exact gen_ne_zero hv hnr h rfl

end Barrier
