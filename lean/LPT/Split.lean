import LPT.Jevons

/-!
# Splitting / translations (Carnielli–Coniglio–Gabbay–Gouveia–Sernadas, ch. 9)

A grammatical translation maps a connective to a formula (morphisms of sSig).  The term results
give semantics-preserving grammatical translations; here we record the obstruction:
`luk_term_goldbach_pow_two`: if →Ł is a term operation of M_n(G) (n ≥ 3), then n = 2ᵏ.
With `luk_imp_goldbach_term` this is an iff.
-/

namespace Barrier
open Karpenko

theorem luk_term_goldbach_pow_two (n : ℕ) (hn : 3 ≤ n)
    (h : ∃ φ : Fm, ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) → evalP PG n ρ φ = impL n (ρ 0) (ρ 1)) :
    ∃ k, n = 2 ^ k := by
  obtain ⟨φ, hφ⟩ := h
  rw [← tautology_iff_pow_two n hn]
  -- every v reaches n: φ(v, v) = v →Ł v = n
  have hr : ∀ v, v ≤ n → Reaches PG n v := by
    intro v hv
    refine ⟨φ, ?_⟩
    rw [hφ _ (fun _ => hv)]; unfold impL; omega
  obtain ⟨ψ, hψ⟩ := (taut_iff_reaches PG n).2 hr
  exact ⟨ψ, fun ρ hρ => by rw [← evalP_PG]; exact hψ ρ hρ⟩

/-- **the Łukasiewicz implication is a term of the Goldbach matrix iff n is a power of 2** -/
theorem luk_term_goldbach_iff (n : ℕ) (hn : 3 ≤ n) :
    (∃ φ : Fm, ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) → evalP PG n ρ φ = impL n (ρ 0) (ρ 1)) ↔
      ∃ k, n = 2 ^ k := by
  constructor
  · exact luk_term_goldbach_pow_two n hn
  · rintro ⟨k, rfl⟩; exact luk_imp_goldbach_term k

end Barrier
