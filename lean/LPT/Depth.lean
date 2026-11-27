import LPT.Reduced

/-!
# Depth of tautologies, and why ultraproducts lose them

If P marks no pair of even numbers (true for the Goldbach predicate), then under the
valuation x ↦ 2 a formula of depth d only takes even values in the two boundary bands
[2, 2^(d+1)] ∪ [n − 2^(d+1), n − 2], as long as 2^(d+2) < n: it can reach neither the
liar n/2 nor the top n.  Hence (`taut_depth_lower`) every tautology of Mₙ(P), n even, has
2^(depth+2) ≥ n, i.e. **depth ≥ log₂ n − 2**.  For n = 2ᵏ the explicit tautology
g^{2k}(x) → g^{2k}(x) has depth 4k + 1, so the depth is Θ(log n).

Consequence (`no_taut_reduced`): in every reduced product ∏ Mₙ(P)/F with F ≤ cofinite,
F ≠ ⊥, concentrating on even n, **no formula is a tautology** — although each factor
M_{2^k}(P) has one.  Validity is lost in the limit; satisfiability of τ is not
(`los_tau`).
-/

namespace Barrier
open Karpenko Filter

/-- depth of a formula -/
def _root_.Karpenko.Fm.depth : Fm → ℕ
  | .var _ => 0
  | .neg a => a.depth + 1
  | .imp a b => max a.depth b.depth + 1

/-- even interior value in a boundary band of width B -/
def InBand (n B x : ℕ) : Prop := 0 < x ∧ x < n ∧ x % 2 = 0 ∧ (x ≤ B ∨ n ≤ x + B)

variable {P : ℕ → ℕ → Prop} [DecidableRel P]

lemma InBand.mono {n B B' x : ℕ} (h : InBand n B x) (hB : B ≤ B') : InBand n B' x := by
  obtain ⟨h1, h2, h3, h4⟩ := h; exact ⟨h1, h2, h3, by omega⟩

lemma band_neg {n B x : ℕ} (hn : n % 2 = 0) (h : InBand n B x) : InBand n B (n - x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h; exact ⟨by omega, by omega, by omega, by omega⟩

lemma band_imp {n B x y : ℕ} (hn : n % 2 = 0) (hB : 4 * B < n)
    (hP : ∀ a b, a % 2 = 0 → b % 2 = 0 → ¬ P a b)
    (hx : InBand n B x) (hy : InBand n B y) : InBand n (2 * B) (impP P n x y) := by
  obtain ⟨x1, x2, x3, x4⟩ := hx
  obtain ⟨y1, y2, y3, y4⟩ := hy
  unfold impP InBand
  split_ifs with h1 h2 h3 h4 h5 h6 <;> first
    | omega
    | exact absurd h4.2 (hP x y x3 y3)

/-- under x ↦ 2, a formula of depth d stays in the band of width 2^(d+1) -/
lemma eval_band {n : ℕ} (hn : n % 2 = 0) (hP : ∀ a b, a % 2 = 0 → b % 2 = 0 → ¬ P a b) :
    ∀ φ : Fm, 2 ^ (φ.depth + 2) < n → InBand n (2 ^ (φ.depth + 1)) (evalP P n (fun _ => 2) φ)
  | .var _, h => by
    simp only [Fm.depth, evalP] at h ⊢
    exact ⟨by omega, by omega, by omega, by omega⟩
  | .neg a, h => by
    simp only [Fm.depth] at h ⊢
    have ha := eval_band hn hP a (by
      calc 2 ^ (a.depth + 2) ≤ 2 ^ (a.depth + 1 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ < n := h)
    exact band_neg hn (ha.mono (Nat.pow_le_pow_right (by norm_num) (by omega)))
  | .imp a b, h => by
    simp only [Fm.depth] at h ⊢
    set d := max a.depth b.depth
    have hd : 2 ^ (d + 2) < n := by
      calc 2 ^ (d + 2) ≤ 2 ^ (d + 1 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ < n := h
    have ha := eval_band hn hP a (lt_of_le_of_lt
      (Nat.pow_le_pow_right (by norm_num) (by omega)) hd)
    have hb := eval_band hn hP b (lt_of_le_of_lt
      (Nat.pow_le_pow_right (by norm_num) (by omega)) hd)
    have ha' := ha.mono (Nat.pow_le_pow_right (by norm_num) (show a.depth + 1 ≤ d + 1 by omega))
    have hb' := hb.mono (Nat.pow_le_pow_right (by norm_num) (show b.depth + 1 ≤ d + 1 by omega))
    have h4 : 4 * 2 ^ (d + 1) < n := by
      have : 2 ^ (d + 1 + 2) = 4 * 2 ^ (d + 1) := by rw [pow_add]; ring
      omega
    have := band_imp hn h4 hP ha' hb'
    rwa [show 2 * 2 ^ (d + 1) = 2 ^ (d + 1 + 1) by ring] at this

/-- **Depth lower bound.** If P marks no pair of even numbers and n is even, every
tautology φ of Mₙ(P) satisfies n ≤ 2^(depth φ + 2). -/
theorem taut_depth_lower {n : ℕ} (hn : n % 2 = 0)
    (hP : ∀ a b, a % 2 = 0 → b % 2 = 0 → ¬ P a b) {φ : Fm} (hφ : TautP P n φ) :
    n ≤ 2 ^ (φ.depth + 2) := by
  by_contra hc
  have hb := eval_band hn hP φ (by omega)
  have ht := hφ (fun _ => 2) (fun _ => by
    have : 4 ≤ 2 ^ (φ.depth + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (φ.depth + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega)
  exact absurd ht (by have := hb.2.1; omega)

/-- the Goldbach predicate marks no pair of even numbers whose sum is ≥ 6 — and in fact
none at all among the pairs (a, b) relevant here; stated for the predicate restricted to
the antidiagonal of n with n ≥ 6 -/
lemma goldbach_no_even_pair (a b : ℕ) (ha : a % 2 = 0) (hb : b % 2 = 0) (hab : a ≠ 2 ∨ b ≠ 2) :
    ¬ (a.Prime ∧ b.Prime) := by
  rintro ⟨hpa, hpb⟩
  have h2a : a = 2 := by
    rcases hpa.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero ha) with h | h <;> omega
  have h2b : b = 2 := by
    rcases hpb.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hb) with h | h <;> omega
  omega

/-! ## Reduced products lose all tautologies -/

/-- φ is a tautology of the reduced product ∏ Mₙ(P)/F -/
def TautRed (P : ℕ → ℕ → Prop) [DecidableRel P] (F : Filter ℕ) (φ : Fm) : Prop :=
  ∀ ρ : ℕ → ℕ → ℕ, (∀ i n, ρ i n ≤ n) → ∀ᶠ n in F, evalP P n (fun i => ρ i n) φ = n

/-- **No tautology survives.** If F is a proper filter below the cofinite filter that
concentrates on even n, and P marks no pair of even numbers, then ∏ Mₙ(P)/F has no
tautology. -/
theorem no_taut_reduced (F : Filter ℕ) [F.NeBot] (hF : F ≤ cofinite)
    (hE : ∀ᶠ n in F, n % 2 = 0) (hP : ∀ a b, a % 2 = 0 → b % 2 = 0 → ¬ P a b) (φ : Fm) :
    ¬ TautRed P F φ := by
  intro h
  have h1 := h (fun _ n => min 2 n) (fun _ n => min_le_right _ _)
  have hbig : ∀ᶠ n in F, 2 ^ (φ.depth + 2) < n :=
    hF (eventually_cofinite.2 ((Set.finite_le_nat (2 ^ (φ.depth + 2))).subset
      fun n hn => by simp only [Set.mem_ofPred_eq, not_lt] at hn ⊢; exact hn))
  have : ∀ᶠ n in F, False := (h1.and (hE.and hbig)).mono fun n ⟨hv, hn, hb⟩ => by
    have h4 : 4 ≤ 2 ^ (φ.depth + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (φ.depth + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmin : (fun i => min 2 n) = (fun _ : ℕ => 2) := funext fun _ => by omega
    rw [hmin] at hv
    have := (eval_band hn hP φ hb).2.1
    omega
  exact (this.exists).elim fun _ h => h

/-- For the Goldbach matrix over powers of two ≥ 8: every factor has a tautology
(`tautP_pow_two`), but no nonprincipal reduced product / ultraproduct does. -/
theorem goldbach_no_taut_reduced (F : Filter ℕ) [F.NeBot] (hF : F ≤ cofinite)
    (hE : ∀ᶠ n in F, n % 2 = 0) (φ : Fm) :
    ¬ TautRed (fun a b : ℕ => a.Prime ∧ b.Prime) F φ := by
  intro h
  -- restrict P to pairs not equal to (2,2): on the band (values ≥ 2, sums = n ≥ 8)
  -- the pair (2,2) never occurs, so we use the modified predicate
  set Q : ℕ → ℕ → Prop := fun a b => a.Prime ∧ b.Prime ∧ (a ≠ 2 ∨ b ≠ 2)
  have hQ : ∀ a b, a % 2 = 0 → b % 2 = 0 → ¬ Q a b := fun a b ha hb ⟨h1, h2, h3⟩ =>
    goldbach_no_even_pair a b ha hb h3 ⟨h1, h2⟩
  have hbig : ∀ᶠ n in F, 4 < n :=
    hF (eventually_cofinite.2 ((Set.finite_le_nat 4).subset
      fun n hn => by simp only [Set.mem_ofPred_eq, not_lt] at hn ⊢; exact hn))
  -- for n > 4, impP with the Goldbach predicate and with Q agree (the pair (2,2) sums to 4)
  have hagree : ∀ n, 4 < n → ∀ x y,
      impP (fun a b : ℕ => a.Prime ∧ b.Prime) n x y = impP Q n x y := by
    intro n hn x y
    unfold impP
    by_cases hs : x + y = n
    · have hne : x ≠ 2 ∨ y ≠ 2 := by omega
      simp only [Q, hne, and_true]
    · simp only [hs, ite_false]
  have hev : ∀ n, 4 < n → ∀ (ρ : ℕ → ℕ) ψ,
      evalP (fun a b : ℕ => a.Prime ∧ b.Prime) n ρ ψ = evalP Q n ρ ψ := by
    intro n hn ρ ψ
    induction ψ with
    | var i => rfl
    | neg a ih => simp only [evalP, ih]
    | imp a b iha ihb => simp only [evalP, iha, ihb]; exact hagree n hn _ _
  apply no_taut_reduced (P := Q) F hF hE hQ φ
  intro ρ hρ
  exact ((h ρ hρ).and hbig).mono fun n ⟨h1, h2⟩ => by rw [← hev n h2]; exact h1

end Barrier
