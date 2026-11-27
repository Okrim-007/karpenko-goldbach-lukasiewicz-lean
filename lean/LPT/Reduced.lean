import LPT.Satisfy

/-!
# Reduced products of the matrices Mₙ(P) and the ladder of filters

For a filter F on the index set ℕ, the reduced product ∏ Mₙ(P) / F has as elements the
bounded sequences a (a n ≤ n) modulo `a =ᶠ[F] b`, with pointwise operations
~a = (n ↦ n − a n), a → b = (n ↦ impP P n (a n) (b n)), top = (n ↦ n).
A formula evaluated in the product is evaluated pointwise (`evalProd_apply` is `rfl`), and
an equation holds in the reduced product iff it holds F-eventually.  So

  ∏ Mₙ(P) / F ⊨ ∃x τ(x) = ⊤     is     `SatRed P F`.

**Łoś for γ ≡ ∃x τ(x) = ⊤** (`los_tau`) holds for every filter, not only ultrafilters
(γ is positive existential).  For the Goldbach matrix and I = {even n ≥ 8},
C = {n ∈ I : n is not a sum of two distinct primes}:

* `goldbach_iff_product`   : F = 𝓟 I (direct product)       ⇔  C = ∅   (Goldbach, Π₁)
* `finite_iff_cofinite`    : F = cofinite ⊓ 𝓟 I (Fréchet)   ⇔  C finite (Σ₂)
* `ultra_iff`              : U ultrafilter, I ∈ U           ⇔  C ∉ U
* `exists_negative_iff`    : some nonprincipal U fails γ    ⇔  C infinite
* `sat_of_compl_mem`       : any filter containing I ∖ C satisfies γ (e.g. every ultrafilter
                             extending the density filter, by van der Corput–Čudakov–Estermann).
-/

namespace Barrier
open Karpenko Filter

variable (P : ℕ → ℕ → Prop) [DecidableRel P]

/-- ∏ Mₙ(P) / F ⊨ ∃x τ(x) = ⊤ : a bounded valuation in the product making τ F-eventually top -/
def SatRed (F : Filter ℕ) : Prop :=
  ∃ ρ : ℕ → ℕ → ℕ, (∀ i n, ρ i n ≤ n) ∧ ∀ᶠ n in F, evalP P n (fun i => ρ i n) tauF = n

/-- evaluation in the product is pointwise -/
def evalProd (ρ : ℕ → ℕ → ℕ) (φ : Fm) (n : ℕ) : ℕ := evalP P n (fun i => ρ i n) φ

lemma evalProd_apply (ρ : ℕ → ℕ → ℕ) (φ : Fm) (n : ℕ) :
    evalProd P ρ φ n = evalP P n (fun i => ρ i n) φ := rfl

/-- the value of a formula respects F-equality of valuations (well-definedness on the quotient) -/
lemma evalProd_congr (F : Filter ℕ) {ρ σ : ℕ → ℕ → ℕ} (h : ∀ i, ρ i =ᶠ[F] σ i) (φ : Fm) :
    evalProd P ρ φ =ᶠ[F] evalProd P σ φ := by
  induction φ with
  | var i => exact h i
  | neg a ih => exact ih.mono fun n hn => by simp only [evalProd, evalP] at hn ⊢; rw [hn]
  | imp a b iha ihb =>
    exact (iha.and ihb).mono fun n hn => by simp only [evalProd, evalP] at hn ⊢; rw [hn.1, hn.2]

variable {P}

/-- **Łoś for γ**, valid for every filter -/
theorem los_tau (F : Filter ℕ) (hF : ∀ᶠ n in F, 0 < n) :
    SatRed P F ↔ ∀ᶠ n in F, ∃ v, IsPair P n v := by
  constructor
  · rintro ⟨ρ, hρ, h⟩
    exact (hF.and h).mono fun n hn => ⟨ρ 0 n, (tau_iff_pair hn.1 (hρ 0 n)).1 hn.2⟩
  · intro h
    classical
    let a : ℕ → ℕ := fun n => if hx : ∃ v, IsPair P n v then hx.choose else 0
    have hv : ∀ n v, IsPair P n v → v ≤ n := fun n v h => by obtain ⟨h1, h2, -⟩ := h; omega
    have ha : ∀ n, a n ≤ n := by
      intro n
      by_cases hx : ∃ v, IsPair P n v
      · rw [show a n = hx.choose from dif_pos hx]; exact hv _ _ hx.choose_spec
      · rw [show a n = 0 from dif_neg hx]; omega
    refine ⟨fun _ => a, fun _ n => ha n, (hF.and h).mono fun n hn => ?_⟩
    have hp : IsPair P n (a n) := by rw [show a n = hn.2.choose from dif_pos hn.2]; exact hn.2.choose_spec
    exact (tau_iff_pair (ρ := fun _ => a n) hn.1 (ha n)).2 hp

/-! ## The Goldbach matrix -/

/-- index set: even n ≥ 8 -/
def Idx : Set ℕ := {n | 8 ≤ n ∧ Even n}

/-- exceptional set: even n ≥ 8 that are not sums of two distinct primes -/
def Exc : Set ℕ := {n | n ∈ Idx ∧ ¬ ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = n}

local notation "G" => (fun a b : ℕ => a.Prime ∧ b.Prime)

lemma pair_iff_goldbach {n : ℕ} (hn : n ∈ Idx) :
    (∃ v, IsPair G n v) ↔ ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = n :=
  (tau_sat_iff (by have := hn.1; omega)).symm.trans (tau_sat_goldbach hn.1 hn.2)

lemma idx_pos : ∀ n ∈ Idx, 0 < n := fun n hn => by have := hn.1; omega

lemma excCompl_iff (n : ℕ) : n ∉ Exc ↔ (n ∈ Idx → ∃ v, IsPair G n v) := by
  constructor
  · intro h hn; exact (pair_iff_goldbach hn).2 (by by_contra hc; exact h ⟨hn, hc⟩)
  · rintro h ⟨hn, hc⟩; exact hc ((pair_iff_goldbach hn).1 (h hn))

/-- general form: any filter containing I and I ∖ C satisfies γ; conversely -/
theorem sat_iff_compl_mem (F : Filter ℕ) (hI : Idx ∈ F) : SatRed G F ↔ Excᶜ ∈ F := by
  have hF : ∀ᶠ n in F, 0 < n := mem_of_superset hI idx_pos
  rw [los_tau F hF]
  constructor
  · intro h
    exact mem_of_superset h fun n hn => (excCompl_iff n).2 fun _ => hn
  · intro h
    exact mem_of_superset (inter_mem h hI) fun n hn => (excCompl_iff n).1 hn.1 hn.2

/-- **Direct product: Goldbach.** -/
theorem goldbach_iff_product : GoldbachDistinct ↔ SatRed G (𝓟 Idx) := by
  rw [sat_iff_compl_mem _ (mem_principal_self _), mem_principal]
  constructor
  · intro h n hn hE; exact hE.2 (h n hn.1 hn.2)
  · intro h n h8 he
    by_contra hc
    exact h ⟨h8, he⟩ ⟨⟨h8, he⟩, hc⟩

/-- **Fréchet: Goldbach for all sufficiently large n.** -/
theorem finite_iff_cofinite : SatRed G (cofinite ⊓ 𝓟 Idx) ↔ Exc.Finite := by
  rw [sat_iff_compl_mem _ (mem_inf_of_right (mem_principal_self _))]
  constructor
  · intro h
    rw [mem_inf_principal] at h
    have h' := mem_cofinite.1 h
    refine h'.subset fun n hn => ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall]
    exact ⟨hn.1, fun h => h hn⟩
  · intro h
    exact mem_inf_of_left (Set.Finite.compl_mem_cofinite h)

/-- **Ultraproducts.** -/
theorem ultra_iff (U : Ultrafilter ℕ) (hI : Idx ∈ U) : SatRed G (U : Filter ℕ) ↔ Exc ∉ U := by
  rw [sat_iff_compl_mem _ hI]; exact Ultrafilter.compl_mem_iff_notMem

/-- **Negative ultraproducts exist iff there are infinitely many exceptions.** -/
theorem exists_negative_iff :
    (∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ cofinite ∧ Idx ∈ U ∧ ¬ SatRed G (U : Filter ℕ)) ↔
      Exc.Infinite := by
  constructor
  · rintro ⟨U, hU, hI, hn⟩
    rw [ultra_iff U hI, not_not] at hn
    intro hfin
    have : Excᶜ ∈ U := hU (Set.Finite.compl_mem_cofinite hfin)
    exact (Ultrafilter.compl_mem_iff_notMem.1 this) hn
  · intro hinf
    have hne : (cofinite ⊓ 𝓟 Exc).NeBot := by
      rw [← frequently_iff_neBot]
      exact frequently_cofinite_iff_infinite.2 hinf
    let U := Ultrafilter.of (cofinite ⊓ 𝓟 Exc)
    have hle : (U : Filter ℕ) ≤ cofinite ⊓ 𝓟 Exc := Ultrafilter.of_le _
    have hE : Exc ∈ U := hle (mem_inf_of_right (mem_principal_self _))
    refine ⟨U, hle.trans inf_le_left, mem_of_superset hE fun n hn => hn.1, ?_⟩
    rw [ultra_iff U (mem_of_superset hE fun n hn => hn.1), not_not]
    exact hE

/-- **Positive side, unconditional form.** Any filter containing I and I ∖ C satisfies γ.
With the density filter D (sets of asymptotic density 1 among even numbers), I ∖ C ∈ D is the
theorem of van der Corput, Čudakov and Estermann (1937–38), so every ultrafilter U ⊇ D gives
an ultraproduct satisfying γ. -/
theorem sat_of_compl_mem (F : Filter ℕ) (hI : Idx ∈ F) (h : Excᶜ ∈ F) : SatRed G F :=
  (sat_iff_compl_mem F hI).2 h

end Barrier
