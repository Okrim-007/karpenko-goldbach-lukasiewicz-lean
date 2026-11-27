import LPT.Quasi

/-!
# An explicit discriminator for n = 4 (certificate)

Construction (`numeric/disc_construct.py`, `numeric/disc_build.py`):
m(u, w) = ~(u → ~w) satisfies m(n, w) = w, m(u, n) = u; with c = χ(x, y) ∈ {0, n},
t(x, y, z) = m(c → z, ~c → x); χ(x, y) = ⋁ₐ m(χₐ(x), χₐ(y)) from unary characteristic terms χₐ.
For n = 4 the unary clone is all of Pol₁ (300 functions), so every χₐ is a term.
So M₅(G) is quasiprimal (Pixley): the converse of `not_quasi_of_no_taut` holds for n = 4.
-/

namespace Barrier
open Karpenko

/-- the discriminator formula for n = 4 (514 nodes) -/
def disc4 : Fm := (.neg (.imp (.imp (.neg (.neg (.imp (.neg (.neg (.neg (.imp (.neg (.neg (.neg (.imp (.neg (.neg (.neg (.imp (.neg (.neg (.imp (.neg (.imp (.imp (.var 0) (.neg (.var 0))) (.imp (.neg (.imp (.neg (.var 0)) (.var 0))) (.imp (.neg (.var 0)) (.var 0))))) (.neg (.neg (.imp (.imp (.var 1) (.neg (.var 1))) (.imp (.neg (.imp (.neg (.var 1)) (.var 1))) (.imp (.neg (.var 1)) (.var 1))))))))) (.neg (.neg (.neg (.imp (.imp (.imp (.neg (.imp (.var 0) (.neg (.var 0)))) (.imp (.var 0) (.imp (.neg (.var 0)) (.var 0)))) (.neg (.imp (.neg (.imp (.var 0) (.neg (.var 0)))) (.imp (.var 0) (.imp (.neg (.var 0)) (.var 0)))))) (.neg (.imp (.imp (.neg (.imp (.var 1) (.neg (.var 1)))) (.imp (.var 1) (.imp (.neg (.var 1)) (.var 1)))) (.neg (.imp (.neg (.imp (.var 1) (.neg (.var 1)))) (.imp (.var 1) (.imp (.neg (.var 1)) (.var 1))))))))))))))) (.neg (.neg (.neg (.imp (.neg (.imp (.neg (.imp (.imp (.neg (.var 0)) (.var 0)) (.neg (.imp (.neg (.var 0)) (.var 0))))) (.imp (.imp (.var 0) (.neg (.var 0))) (.neg (.imp (.var 0) (.neg (.var 0))))))) (.neg (.neg (.imp (.neg (.imp (.imp (.neg (.var 1)) (.var 1)) (.neg (.imp (.neg (.var 1)) (.var 1))))) (.imp (.imp (.var 1) (.neg (.var 1))) (.neg (.imp (.var 1) (.neg (.var 1)))))))))))))))) (.neg (.neg (.neg (.imp (.imp (.imp (.neg (.imp (.neg (.var 0)) (.var 0))) (.imp (.neg (.var 0)) (.imp (.var 0) (.var 0)))) (.neg (.imp (.neg (.imp (.neg (.var 0)) (.var 0))) (.imp (.neg (.var 0)) (.imp (.var 0) (.var 0)))))) (.neg (.imp (.imp (.neg (.imp (.neg (.var 1)) (.var 1))) (.imp (.neg (.var 1)) (.imp (.var 1) (.var 1)))) (.neg (.imp (.neg (.imp (.neg (.var 1)) (.var 1))) (.imp (.neg (.var 1)) (.imp (.var 1) (.var 1))))))))))))))) (.neg (.neg (.neg (.imp (.neg (.imp (.imp (.neg (.var 0)) (.var 0)) (.imp (.neg (.imp (.var 0) (.neg (.var 0)))) (.imp (.var 0) (.neg (.var 0)))))) (.neg (.neg (.imp (.imp (.neg (.var 1)) (.var 1)) (.imp (.neg (.imp (.var 1) (.neg (.var 1)))) (.imp (.var 1) (.neg (.var 1)))))))))))))) (.var 2)) (.neg (.imp (.neg (.neg (.neg (.imp (.neg (.neg (.neg (.imp (.neg (.neg (.neg (.imp (.neg (.neg (.neg (.imp (.neg (.neg (.imp (.neg (.imp (.imp (.var 0) (.neg (.var 0))) (.imp (.neg (.imp (.neg (.var 0)) (.var 0))) (.imp (.neg (.var 0)) (.var 0))))) (.neg (.neg (.imp (.imp (.var 1) (.neg (.var 1))) (.imp (.neg (.imp (.neg (.var 1)) (.var 1))) (.imp (.neg (.var 1)) (.var 1))))))))) (.neg (.neg (.neg (.imp (.imp (.imp (.neg (.imp (.var 0) (.neg (.var 0)))) (.imp (.var 0) (.imp (.neg (.var 0)) (.var 0)))) (.neg (.imp (.neg (.imp (.var 0) (.neg (.var 0)))) (.imp (.var 0) (.imp (.neg (.var 0)) (.var 0)))))) (.neg (.imp (.imp (.neg (.imp (.var 1) (.neg (.var 1)))) (.imp (.var 1) (.imp (.neg (.var 1)) (.var 1)))) (.neg (.imp (.neg (.imp (.var 1) (.neg (.var 1)))) (.imp (.var 1) (.imp (.neg (.var 1)) (.var 1))))))))))))))) (.neg (.neg (.neg (.imp (.neg (.imp (.neg (.imp (.imp (.neg (.var 0)) (.var 0)) (.neg (.imp (.neg (.var 0)) (.var 0))))) (.imp (.imp (.var 0) (.neg (.var 0))) (.neg (.imp (.var 0) (.neg (.var 0))))))) (.neg (.neg (.imp (.neg (.imp (.imp (.neg (.var 1)) (.var 1)) (.neg (.imp (.neg (.var 1)) (.var 1))))) (.imp (.imp (.var 1) (.neg (.var 1))) (.neg (.imp (.var 1) (.neg (.var 1)))))))))))))))) (.neg (.neg (.neg (.imp (.imp (.imp (.neg (.imp (.neg (.var 0)) (.var 0))) (.imp (.neg (.var 0)) (.imp (.var 0) (.var 0)))) (.neg (.imp (.neg (.imp (.neg (.var 0)) (.var 0))) (.imp (.neg (.var 0)) (.imp (.var 0) (.var 0)))))) (.neg (.imp (.imp (.neg (.imp (.neg (.var 1)) (.var 1))) (.imp (.neg (.var 1)) (.imp (.var 1) (.var 1)))) (.neg (.imp (.neg (.imp (.neg (.var 1)) (.var 1))) (.imp (.neg (.var 1)) (.imp (.var 1) (.var 1))))))))))))))) (.neg (.neg (.neg (.imp (.neg (.imp (.imp (.neg (.var 0)) (.var 0)) (.imp (.neg (.imp (.var 0) (.neg (.var 0)))) (.imp (.var 0) (.neg (.var 0)))))) (.neg (.neg (.imp (.imp (.neg (.var 1)) (.var 1)) (.imp (.neg (.imp (.var 1) (.neg (.var 1)))) (.imp (.var 1) (.neg (.var 1))))))))))))))) (.var 0)))))

/-- all variables are < 3 -/
def varsLt3 : Fm → Bool
  | .var i => decide (i < 3)
  | .neg a => varsLt3 a
  | .imp a b => varsLt3 a && varsLt3 b

lemma evalP_congr3 {P : ℕ → ℕ → Prop} [DecidableRel P] {n : ℕ} {ρ ρ' : ℕ → ℕ}
    (h : ∀ i, i < 3 → ρ i = ρ' i) : ∀ φ, varsLt3 φ = true → evalP P n ρ φ = evalP P n ρ' φ
  | .var i, hv => h i (by simpa [varsLt3] using hv)
  | .neg a, hv => by simp only [evalP, evalP_congr3 h a hv]
  | .imp a b, hv => by
    simp only [varsLt3, Bool.and_eq_true] at hv
    simp only [evalP, evalP_congr3 h a hv.1, evalP_congr3 h b hv.2]

def val3 (a b c : ℕ) : ℕ → ℕ := fun i => if i = 0 then a else if i = 1 then b else c

lemma disc4_vars : varsLt3 disc4 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma disc4_table : ∀ a b c : Fin 5,
    evalP PG 4 (val3 a b c) disc4 = if (a : ℕ) = b then (c : ℕ) else a := by decide

/-- **M₅(G) is quasiprimal**: `disc4` is the discriminator -/
theorem isDisc_four : IsDisc PG 4 disc4 := by
  intro ρ hρ
  have e := evalP_congr3 (P := PG) (n := 4) (ρ := ρ) (ρ' := val3 (ρ 0) (ρ 1) (ρ 2))
    (by intro i hi; unfold val3; interval_cases i <;> simp) disc4 disc4_vars
  rw [e]
  have := disc4_table ⟨ρ 0, by have := hρ 0; omega⟩ ⟨ρ 1, by have := hρ 1; omega⟩
    ⟨ρ 2, by have := hρ 2; omega⟩
  simpa using this

end Barrier
