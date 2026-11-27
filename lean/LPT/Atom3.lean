import LPT.Local

/-!
# The atom of order 3: a two-element subalgebra with an inner automorphism

Let n = 3a, a ≥ 1, and A = {a, 2a} (the non-zero elements of the subgroup of order 3 of ℤ/n).
If the antidiagonal pair (a, 2a) is **not** designated by P, then:

* `imp_atom3`: on A the implication of Mₙ(P) is the first projection, x → y = x;
  negation swaps a ↔ 2a.  So A is a two-element subalgebra.
* `eval_atom3`: every formula φ, evaluated on A, is either its head variable or its negation:
  evalP ρ φ = ρ(head φ) or n − ρ(head φ), according to the parity of negations on the head
  path.  The term functions on A are exactly projections and negated projections.
* `pres_atom3`: hence every term operation of Mₙ(P) preserves the binary relation
  R = {(a, 2a), (2a, a)} (the graph of ~ on A) — an invariant of the clone that is not a
  product of subuniverses.  This explains |T₁| = |Pol₁| / 2 for n = 3, 6.
* `closed_pair_iff`: conversely, a symmetric pair {b, n − b} with 0 < b < n − b is closed
  under → (for any P) only if n = 3b: the atom of order 3 is the only such pair.
* `goldbach_atom3_unmarked`: for Goldbach's P (both prime) the pair (a, 2a) is never marked.
-/

namespace Barrier
open Karpenko

variable {P : ℕ → ℕ → Prop} [DecidableRel P]

/-- leftmost variable of a formula -/
def head : Fm → ℕ
  | .var i => i
  | .neg a => head a
  | .imp a _ => head a

/-- parity of negations on the leftmost path -/
def negPar : Fm → Bool
  | .var _ => false
  | .neg a => !negPar a
  | .imp a _ => negPar a

/-- the pair (a, 2a) is not designated -/
def Unmarked (P : ℕ → ℕ → Prop) (a : ℕ) : Prop := ¬ (a % 2 = (2 * a) % 2 ∧ P a (2 * a))

def InA (a x : ℕ) : Prop := x = a ∨ x = 2 * a

lemma neg_InA {a x : ℕ} (hx : InA a x) : InA a (3 * a - x) := by
  rcases hx with rfl | rfl
  · right; omega
  · left; omega

/-- on A = {a, 2a}, implication is the first projection -/
theorem imp_atom3 {a x y : ℕ} (ha : 0 < a) (hP : Unmarked P a) (hx : InA a x) (hy : InA a y) :
    impP P (3 * a) x y = x := by
  unfold Unmarked at hP
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> unfold impP
  · rw [if_neg (by omega), if_pos (by omega)]
  · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg hP]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
  · rw [if_neg (by omega), if_pos (by omega)]

/-- every formula evaluated on A is its head variable or the negation of it -/
theorem eval_atom3 {a : ℕ} (ha : 0 < a) (hP : Unmarked P a) {ρ : ℕ → ℕ}
    (hρ : ∀ i, InA a (ρ i)) (φ : Fm) :
    evalP P (3 * a) ρ φ =
      if negPar φ then 3 * a - ρ (head φ) else ρ (head φ) := by
  have mem : ∀ ψ : Fm, InA a (evalP P (3 * a) ρ ψ) := by
    intro ψ
    induction ψ with
    | var i => exact hρ i
    | neg b ih => exact neg_InA ih
    | imp b c ihb ihc =>
      show InA a (impP P (3 * a) _ _)
      rw [imp_atom3 ha hP ihb ihc]; exact ihb
  induction φ with
  | var i => rfl
  | neg b ih =>
    show 3 * a - evalP P (3 * a) ρ b = _
    rw [ih]
    simp only [negPar, head]
    have := hρ (head b)
    generalize ρ (head b) = u at this ⊢
    by_cases hb : negPar b = true
    · simp only [hb, Bool.not_true, Bool.false_eq_true, if_false, if_true]
      rcases this with rfl | rfl <;> omega
    · simp only [hb, Bool.not_false, if_true, Bool.false_eq_true, if_false]
  | imp b c ihb _ =>
    show impP P (3 * a) _ _ = _
    rw [imp_atom3 ha hP (mem b) (mem c), ihb]
    rfl

/-- the graph of ~ on A -/
def R3 (a x y : ℕ) : Prop := (x = a ∧ y = 2 * a) ∨ (x = 2 * a ∧ y = a)

/-- **every term operation preserves R₃** (an inner automorphism of the atom of order 3) -/
theorem pres_atom3 {a : ℕ} (ha : 0 < a) (hP : Unmarked P a) {ρ ρ' : ℕ → ℕ}
    (hR : ∀ i, R3 a (ρ i) (ρ' i)) (φ : Fm) :
    R3 a (evalP P (3 * a) ρ φ) (evalP P (3 * a) ρ' φ) := by
  have hA : ∀ i, InA a (ρ i) := fun i => by rcases hR i with h | h <;> [left; right] <;> exact h.1
  have hA' : ∀ i, InA a (ρ' i) := fun i => by
    rcases hR i with h | h <;> [right; left] <;> exact h.2
  rw [eval_atom3 ha hP hA, eval_atom3 ha hP hA']
  have h := hR (head φ)
  generalize ρ (head φ) = u at h ⊢
  generalize ρ' (head φ) = u' at h ⊢
  unfold R3 at h ⊢
  by_cases hb : negPar φ = true
  · simp only [hb, if_true]; omega
  · simp only [hb, Bool.false_eq_true, if_false]; omega

/-- **uniqueness**: a symmetric pair {b, n − b}, 0 < b < n − b, closed under → (for any P)
forces n = 3b -/
theorem closed_pair_iff {n b : ℕ} (hb : 0 < b) (hbn : b < n - b)
    (hcl : impP P n (n - b) b = b ∨ impP P n (n - b) b = n - b) : n = 3 * b := by
  have : impP P n (n - b) b = 2 * b := by
    unfold impP
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
  rw [this] at hcl
  omega

/-- for Goldbach's predicate the pair (a, 2a) is never marked -/
theorem goldbach_atom3_unmarked (a : ℕ) :
    Unmarked (fun x y => x.Prime ∧ y.Prime) a := by
  rintro ⟨hpar, ha, h2a⟩
  rcases Nat.even_or_odd a with ⟨k, hk⟩ | hodd
  · -- a even: 2a is an even prime, so 2a = 2, a = 1, contradiction with a even
    have := h2a.eq_one_or_self_of_dvd 2 ⟨a, rfl⟩
    rcases this with h | h <;> omega
  · -- a odd: parity of a and 2a differ
    rcases hodd with ⟨k, hk⟩; omega


/-! ## The swap is an automorphism of the four-element subalgebra {0, a, 2a, n} -/

def InS4 (a x : ℕ) : Prop := x = 0 ∨ x = a ∨ x = 2 * a ∨ x = 3 * a

/-- the swap a ↔ 2a, identity elsewhere -/
def swap3 (a x : ℕ) : ℕ := if x = a then 2 * a else if x = 2 * a then a else x

lemma swap3_InS4 {a x : ℕ} (hx : InS4 a x) : InS4 a (swap3 a x) := by
  unfold swap3
  rcases hx with rfl | rfl | rfl | rfl <;> unfold InS4 <;> split_ifs <;> omega

lemma neg_InS4 {a x : ℕ} (hx : InS4 a x) : InS4 a (3 * a - x) := by
  unfold InS4 at *; omega

lemma imp_InS4 {a x y : ℕ} (ha : 0 < a) (hP : Unmarked P a) (hx : InS4 a x) (hy : InS4 a y) :
    InS4 a (impP P (3 * a) x y) := by
  unfold Unmarked at hP
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    unfold impP InS4 <;> split_ifs <;> omega

lemma swap3_neg {a x : ℕ} (ha : 0 < a) (hx : InS4 a x) :
    swap3 a (3 * a - x) = 3 * a - swap3 a x := by
  unfold swap3; rcases hx with rfl | rfl | rfl | rfl <;> split_ifs <;> omega

lemma swap3_0 (a : ℕ) : swap3 a 0 = 0 := by unfold swap3; split_ifs <;> omega
lemma swap3_a {a : ℕ} : swap3 a a = 2 * a := by unfold swap3; simp
lemma swap3_2a {a : ℕ} (ha : 0 < a) : swap3 a (2 * a) = a := by
  unfold swap3; rw [if_neg (by omega), if_pos rfl]
lemma swap3_3a {a : ℕ} (ha : 0 < a) : swap3 a (3 * a) = 3 * a := by
  unfold swap3; rw [if_neg (by omega), if_neg (by omega)]

lemma swap3_fix {a x : ℕ} (h1 : x ≠ a) (h2 : x ≠ 2 * a) : swap3 a x = x := by
  unfold swap3; rw [if_neg h1, if_neg h2]

private lemma iv00 {a : ℕ} (ha : 0 < a) (hP : Unmarked P a) :
    impP P (3 * a) 0 0 = (3 * a) := by
  unfold Unmarked at hP; unfold impP; split_ifs <;> first | omega | (exfalso; tauto)

private lemma iv01 {a : ℕ} (ha : 0 < a) (hP : Unmarked P a) :
    impP P (3 * a) 0 a = (3 * a) := by
  unfold Unmarked at hP; unfold impP; split_ifs <;> first | omega | (exfalso; tauto)

private lemma iv02 {a : ℕ} (ha : 0 < a) (hP : Unmarked P a) :
    impP P (3 * a) 0 (2 * a) = (3 * a) := by
  unfold Unmarked at hP; unfold impP; split_ifs <;> first | omega | (exfalso; tauto)

private lemma iv03 {a : ℕ} (ha : 0 < a) (hP : Unmarked P a) :
    impP P (3 * a) 0 (3 * a) = (3 * a) := by
  unfold Unmarked at hP; unfold impP; split_ifs <;> first | omega | (exfalso; tauto)

private lemma iv10 {a : ℕ} (ha : 0 < a) (hP : Unmarked P a) :
    impP P (3 * a) a 0 = (2 * a) := by
  unfold Unmarked at hP; unfold impP; split_ifs <;> first | omega | (exfalso; tauto)

private lemma iv11 {a : ℕ} (ha : 0 < a) (hP : Unmarked P a) :
    impP P (3 * a) a a = a := by
  unfold Unmarked at hP; unfold impP; split_ifs <;> first | omega | (exfalso; tauto)

private lemma iv12 {a : ℕ} (ha : 0 < a) (hP : Unmarked P a) :
    impP P (3 * a) a (2 * a) = a := by
  unfold Unmarked at hP; unfold impP; split_ifs <;> first | omega | (exfalso; tauto)

private lemma iv13 {a : ℕ} (ha : 0 < a) (hP : Unmarked P a) :
    impP P (3 * a) a (3 * a) = (3 * a) := by
  unfold Unmarked at hP; unfold impP; split_ifs <;> first | omega | (exfalso; tauto)

private lemma iv20 {a : ℕ} (ha : 0 < a) (hP : Unmarked P a) :
    impP P (3 * a) (2 * a) 0 = a := by
  unfold Unmarked at hP; unfold impP; split_ifs <;> first | omega | (exfalso; tauto)

private lemma iv21 {a : ℕ} (ha : 0 < a) (hP : Unmarked P a) :
    impP P (3 * a) (2 * a) a = (2 * a) := by
  unfold Unmarked at hP; unfold impP; split_ifs <;> first | omega | (exfalso; tauto)

private lemma iv22 {a : ℕ} (ha : 0 < a) (hP : Unmarked P a) :
    impP P (3 * a) (2 * a) (2 * a) = (2 * a) := by
  unfold Unmarked at hP; unfold impP; split_ifs <;> first | omega | (exfalso; tauto)

private lemma iv23 {a : ℕ} (ha : 0 < a) (hP : Unmarked P a) :
    impP P (3 * a) (2 * a) (3 * a) = (3 * a) := by
  unfold Unmarked at hP; unfold impP; split_ifs <;> first | omega | (exfalso; tauto)

private lemma iv30 {a : ℕ} (ha : 0 < a) (hP : Unmarked P a) :
    impP P (3 * a) (3 * a) 0 = 0 := by
  unfold Unmarked at hP; unfold impP; split_ifs <;> first | omega | (exfalso; tauto)

private lemma iv31 {a : ℕ} (ha : 0 < a) (hP : Unmarked P a) :
    impP P (3 * a) (3 * a) a = a := by
  unfold Unmarked at hP; unfold impP; split_ifs <;> first | omega | (exfalso; tauto)

private lemma iv32 {a : ℕ} (ha : 0 < a) (hP : Unmarked P a) :
    impP P (3 * a) (3 * a) (2 * a) = (2 * a) := by
  unfold Unmarked at hP; unfold impP; split_ifs <;> first | omega | (exfalso; tauto)

private lemma iv33 {a : ℕ} (ha : 0 < a) (hP : Unmarked P a) :
    impP P (3 * a) (3 * a) (3 * a) = (3 * a) := by
  unfold Unmarked at hP; unfold impP; split_ifs <;> first | omega | (exfalso; tauto)

lemma swap3_imp {a x y : ℕ} (ha : 0 < a) (hP : Unmarked P a) (hx : InS4 a x) (hy : InS4 a y) :
    swap3 a (impP P (3 * a) x y) = impP P (3 * a) (swap3 a x) (swap3 a y) := by
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    simp only [swap3_0, swap3_a, swap3_2a ha, swap3_3a ha]
  · simp only [iv00 ha hP, iv00 ha hP, swap3_0, swap3_a, swap3_2a ha, swap3_3a ha]
  · simp only [iv01 ha hP, iv02 ha hP, swap3_0, swap3_a, swap3_2a ha, swap3_3a ha]
  · simp only [iv02 ha hP, iv01 ha hP, swap3_0, swap3_a, swap3_2a ha, swap3_3a ha]
  · simp only [iv03 ha hP, iv03 ha hP, swap3_0, swap3_a, swap3_2a ha, swap3_3a ha]
  · simp only [iv10 ha hP, iv20 ha hP, swap3_0, swap3_a, swap3_2a ha, swap3_3a ha]
  · simp only [iv11 ha hP, iv22 ha hP, swap3_0, swap3_a, swap3_2a ha, swap3_3a ha]
  · simp only [iv12 ha hP, iv21 ha hP, swap3_0, swap3_a, swap3_2a ha, swap3_3a ha]
  · simp only [iv13 ha hP, iv23 ha hP, swap3_0, swap3_a, swap3_2a ha, swap3_3a ha]
  · simp only [iv20 ha hP, iv10 ha hP, swap3_0, swap3_a, swap3_2a ha, swap3_3a ha]
  · simp only [iv21 ha hP, iv12 ha hP, swap3_0, swap3_a, swap3_2a ha, swap3_3a ha]
  · simp only [iv22 ha hP, iv11 ha hP, swap3_0, swap3_a, swap3_2a ha, swap3_3a ha]
  · simp only [iv23 ha hP, iv13 ha hP, swap3_0, swap3_a, swap3_2a ha, swap3_3a ha]
  · simp only [iv30 ha hP, iv30 ha hP, swap3_0, swap3_a, swap3_2a ha, swap3_3a ha]
  · simp only [iv31 ha hP, iv32 ha hP, swap3_0, swap3_a, swap3_2a ha, swap3_3a ha]
  · simp only [iv32 ha hP, iv31 ha hP, swap3_0, swap3_a, swap3_2a ha, swap3_3a ha]
  · simp only [iv33 ha hP, iv33 ha hP, swap3_0, swap3_a, swap3_2a ha, swap3_3a ha]

/-- **the swap a ↔ 2a is an automorphism of the subalgebra {0, a, 2a, n}**: every formula
commutes with it -/
theorem eval_swap3 {a : ℕ} (ha : 0 < a) (hP : Unmarked P a) {ρ : ℕ → ℕ}
    (hρ : ∀ i, InS4 a (ρ i)) (φ : Fm) :
    InS4 a (evalP P (3 * a) ρ φ) ∧
      evalP P (3 * a) (fun i => swap3 a (ρ i)) φ = swap3 a (evalP P (3 * a) ρ φ) := by
  induction φ with
  | var i => exact ⟨hρ i, rfl⟩
  | neg b ih =>
    refine ⟨neg_InS4 ih.1, ?_⟩
    show 3 * a - evalP P (3 * a) _ b = _
    rw [ih.2, ← swap3_neg ha ih.1]; rfl
  | imp b c ihb ihc =>
    refine ⟨imp_InS4 ha hP ihb.1 ihc.1, ?_⟩
    show impP P (3 * a) (evalP P (3 * a) _ b) (evalP P (3 * a) _ c) = _
    rw [ihb.2, ihc.2, ← swap3_imp ha hP ihb.1 ihc.1]; rfl

end Barrier
