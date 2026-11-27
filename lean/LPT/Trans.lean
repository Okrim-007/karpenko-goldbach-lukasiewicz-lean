import LPT.LukEq

/-!
# Translating formulas between term-equivalent matrices

A generic evaluator `evalOp op` for formulas in (~, →) with an arbitrary implication `op`, and
`eval_tr`: if a binary formula T computes `op₁` in the `op₂`-algebra, then every formula of the
`op₁`-algebra has a translation computing the same function in the `op₂`-algebra.
Consequences: the Goldbach implication is a term of Ł_{2^k+1} and →Ł is a term of M_{2^k}(G).
-/

namespace Barrier
open Karpenko

def evalOp (op : ℕ → ℕ → ℕ) (n : ℕ) (ρ : ℕ → ℕ) : Fm → ℕ
  | .var i => ρ i
  | .neg a => n - evalOp op n ρ a
  | .imp a b => op (evalOp op n ρ a) (evalOp op n ρ b)

lemma evalP_eq_op {P : ℕ → ℕ → Prop} [DecidableRel P] (n : ℕ) (ρ : ℕ → ℕ) :
    ∀ φ, evalP P n ρ φ = evalOp (impP P n) n ρ φ
  | .var _ => rfl
  | .neg a => by simp only [evalP, evalOp, evalP_eq_op n ρ a]
  | .imp a b => by simp only [evalP, evalOp, evalP_eq_op n ρ a, evalP_eq_op n ρ b]

lemma evalL_eq_op (n : ℕ) (ρ : ℕ → ℕ) : ∀ φ, evalL n ρ φ = evalOp (impL n) n ρ φ
  | .var _ => rfl
  | .neg a => by simp only [evalL, evalOp, evalL_eq_op n ρ a]
  | .imp a b => by simp only [evalL, evalOp, evalL_eq_op n ρ a, evalL_eq_op n ρ b]

/-- substitute A for variable 0 and B for every other variable -/
def sub2 (A B : Fm) : Fm → Fm
  | .var i => if i = 0 then A else B
  | .neg a => .neg (sub2 A B a)
  | .imp a b => .imp (sub2 A B a) (sub2 A B b)

lemma evalOp_sub2 (op : ℕ → ℕ → ℕ) (n : ℕ) (ρ : ℕ → ℕ) (A B : Fm) :
    ∀ φ, evalOp op n ρ (sub2 A B φ) =
      evalOp op n (fun i => if i = 0 then evalOp op n ρ A else evalOp op n ρ B) φ
  | .var i => by by_cases h : i = 0 <;> simp [sub2, evalOp, h]
  | .neg a => by simp only [sub2, evalOp, evalOp_sub2 op n ρ A B a]
  | .imp a b => by simp only [sub2, evalOp, evalOp_sub2 op n ρ A B a, evalOp_sub2 op n ρ A B b]

/-- translation: replace each → by the formula T -/
def tr (T : Fm) : Fm → Fm
  | .var i => .var i
  | .neg a => .neg (tr T a)
  | .imp a b => sub2 (tr T a) (tr T b) T

lemma evalOp_le {op : ℕ → ℕ → ℕ} {n : ℕ} (hop : ∀ x y, x ≤ n → y ≤ n → op x y ≤ n)
    {ρ : ℕ → ℕ} (hρ : ∀ i, ρ i ≤ n) : ∀ φ, evalOp op n ρ φ ≤ n
  | .var i => hρ i
  | .neg _ => by simp only [evalOp]; omega
  | .imp a b => hop _ _ (evalOp_le hop hρ a) (evalOp_le hop hρ b)

theorem eval_tr {op₁ op₂ : ℕ → ℕ → ℕ} {n : ℕ} (T : Fm)
    (hop₂ : ∀ x y, x ≤ n → y ≤ n → op₂ x y ≤ n)
    (hT : ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) → evalOp op₂ n ρ T = op₁ (ρ 0) (ρ 1))
    {ρ : ℕ → ℕ} (hρ : ∀ i, ρ i ≤ n) :
    ∀ φ, evalOp op₂ n ρ (tr T φ) = evalOp op₁ n ρ φ
  | .var _ => rfl
  | .neg a => by simp only [tr, evalOp, eval_tr T hop₂ hT hρ a]
  | .imp a b => by
    simp only [tr, evalOp]
    rw [evalOp_sub2, hT _ (fun i => by
      by_cases h : i = 0 <;> simp only [h, if_true, if_false] <;> exact evalOp_le hop₂ hρ _)]
    simp only [if_true, show (1 : ℕ) ≠ 0 by omega, if_false, eval_tr T hop₂ hT hρ a,
      eval_tr T hop₂ hT hρ b]

lemma impP_le' {P : ℕ → ℕ → Prop} [DecidableRel P] {n : ℕ} :
    ∀ x y, x ≤ n → y ≤ n → impP P n x y ≤ n := fun _ _ hx hy => impP_le P hx hy
lemma impL_le' {n : ℕ} : ∀ x y, x ≤ n → y ≤ n → impL n x y ≤ n := by
  intro x y _ _; unfold impL; omega

/-- **the Goldbach implication is a term operation of Ł_{2^k+1}** -/
theorem goldbach_imp_luk_term (k : ℕ) : ∃ φ : Fm, ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ 2 ^ k) →
    evalL (2 ^ k) ρ φ = impP PG (2 ^ k) (ρ 0) (ρ 1) := by
  obtain ⟨T, hT⟩ := empty_imp_luk_term (2 ^ k)        -- →∅ in Ł
  obtain ⟨φ, hφ⟩ := goldbach_imp_term k                -- →G in M(∅)
  refine ⟨tr T φ, fun ρ hρ => ?_⟩
  rw [evalL_eq_op, eval_tr T impL_le' (fun ρ hρ => by rw [← evalL_eq_op]; exact hT ρ hρ) hρ,
    ← evalP_eq_op]
  exact hφ ρ hρ

/-- **→Ł is a term operation of M_{2^k}(G)** -/
theorem luk_imp_goldbach_term (k : ℕ) : ∃ φ : Fm, ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ 2 ^ k) →
    evalP PG (2 ^ k) ρ φ = impL (2 ^ k) (ρ 0) (ρ 1) := by
  obtain ⟨T, hT⟩ := empty_imp_term k                   -- →∅ in M(G)
  obtain ⟨φ, hφ⟩ := luk_imp_empty_term k               -- →Ł in M(∅)
  refine ⟨tr T φ, fun ρ hρ => ?_⟩
  rw [evalP_eq_op, eval_tr T impP_le' (fun ρ hρ => by rw [← evalP_eq_op]; exact hT ρ hρ) hρ,
    ← evalP_eq_op]
  exact hφ ρ hρ

end Barrier
