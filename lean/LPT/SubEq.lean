import LPT.Atom3

/-!
# Finn's framework is blind to Goldbach: Mₙ(G) and Mₙ(∅) have the same subuniverses

In the Rosenberg/Finn picture a clone is described by its invariant relations, the most basic
being subuniverses (Finn: the Łukasiewicz clone is ⋂ Pol(S_d), d ∣ n).  Here:

* `impP_cases`: for any P, x →ᴾ y is either x →^∅ y or n (the latter only on a designated pair).
* `closed_gen`: a closed set containing v contains everything one-generated from v.
* `sub_goldbach_eq`: **a set is a subuniverse of Mₙ(G) iff it is a subuniverse of Mₙ(∅)**
  (∅ = the empty predicate).  The reason: a Goldbach point x is coprime to n, so by Euclid it
  generates 1, all of (0, n), hence the liar n/2 and n = n/2 → n/2; designating the pair adds
  nothing.

So the whole lattice of subuniverses — the data of Finn's theorem — does not see Goldbach pairs.
Together with `Atom3` (the only non-trivial internal isomorphisms are on the atom of order 3,
which never contains a Goldbach point) this supports the conjecture that the two matrices are
term-equivalent (numerically: `numeric/clone_equiv.py`).
-/

namespace Barrier
open Karpenko

/-- the empty predicate -/
def PE : ℕ → ℕ → Prop := fun _ _ => False
instance : DecidableRel PE := fun _ _ => isFalse id

/-- the Goldbach predicate -/
def PG : ℕ → ℕ → Prop := fun a b => a.Prime ∧ b.Prime
instance : DecidableRel PG := fun a b => inferInstanceAs (Decidable (a.Prime ∧ b.Prime))

def Closed (P : ℕ → ℕ → Prop) [DecidableRel P] (n : ℕ) (S : Set ℕ) : Prop :=
  (∀ x ∈ S, n - x ∈ S) ∧ ∀ x ∈ S, ∀ y ∈ S, impP P n x y ∈ S

variable {P : ℕ → ℕ → Prop} [DecidableRel P]

/-- designating a pair only ever turns the value x into n -/
lemma impP_cases (n x y : ℕ) :
    impP P n x y = impP PE n x y ∨
      (0 < x ∧ x < y ∧ y < n ∧ x + y = n ∧ x % 2 = y % 2 ∧ P x y ∧ impP P n x y = n ∧
        impP PE n x y = x) := by
  unfold impP PE
  split_ifs <;> simp_all

lemma closed_gen {n : ℕ} {S : Set ℕ} (hS : Closed P n S) {v : ℕ} (hv : v ∈ S) :
    ∀ x, Gen P n v x → x ∈ S := by
  rintro x ⟨φ, rfl⟩
  induction φ with
  | var i => exact hv
  | neg a ih => exact hS.1 _ ih
  | imp a b iha ihb => exact hS.2 _ iha _ ihb

/-- **subuniverses of Mₙ(G) and Mₙ(∅) coincide** -/
theorem sub_goldbach_eq (n : ℕ) (S : Set ℕ) : Closed PG n S ↔ Closed PE n S := by
  constructor
  · rintro ⟨hn, hi⟩
    refine ⟨hn, fun x hx y hy => ?_⟩
    rcases impP_cases (P := PG) n x y with h | ⟨-, -, -, -, -, -, -, h⟩
    · exact h ▸ hi x hx y hy
    · rw [h]; exact hx
  · intro hE
    refine ⟨hE.1, fun x hx y hy => ?_⟩
    rcases impP_cases (P := PG) n x y with h | ⟨hx0, hxy, hyn, hsum, hpar, ⟨hpx, hpy⟩, h, -⟩
    · rw [h]; exact hE.2 x hx y hy
    · rw [h]
      -- x is a Goldbach point: coprime to n, generates 1, hence the liar and n
      have hyx : y = n - x := by omega
      rw [hyx] at hpy
      have hc : Nat.Coprime x n := goldbach_point_coprime hpx hpy (by omega)
      have h1 : Gen PE n x 1 := by
        have := gen_gcd (P := PE) (v := x) n x (n - x) (by omega) hx0 (by omega) (by omega)
          (by omega) (gen_self n x) (gen_neg (gen_self n x))
        rwa [Nat.gcd_sub_self_right (by omega), hc] at this
      -- n is even: x, n − x are primes of the same parity and x < n − x
      have hodd : x % 2 = 1 := by
        rcases hpx.eq_two_or_odd with h2 | h2
        · exfalso
          rcases hpy.eq_two_or_odd with h3 | h3 <;> omega
        · exact h2
      obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hmgen : Gen PE n x m := by
        have := gen_mul (P := PE) h1 one_pos m (by omega) (by omega)
        simpa using this
      have hnn : impP PE n m m = n := by
        unfold impP PE; split_ifs <;> omega
      have hg := gen_imp hmgen hmgen
      rw [hnn] at hg
      exact closed_gen hE hx n hg

end Barrier
