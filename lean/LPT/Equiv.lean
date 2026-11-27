import LPT.Sep

/-!
# The Goldbach implication is a term operation of M_{2^k}(∅)

With the characteristic unary terms χₐ of M_{2^k}(∅) (from `separation`),
  c(x, y) = ⋁_{a Goldbach-marked} m(χₐ(x), χ_{n−a}(y))   (Boolean: n iff (x, y) is a marked pair)
and  x →^G y = ~c(x, y) → (x →^∅ y).
So designating Goldbach pairs adds nothing to the clone of M_{2^k}(∅).
-/

namespace Barrier
open Karpenko

/-- one-sided separating formulas for ∅ at n = 2ᵏ -/
lemma sepf_exists (k : ℕ) : ∃ f : ℕ → ℕ → Fm, ∀ a b, a ≤ 2 ^ k → b ≤ 2 ^ k → a ≠ b →
    evalP PE (2 ^ k) (fun _ => a) (f a b) = 2 ^ k ∧
      evalP PE (2 ^ k) (fun _ => b) (f a b) ≠ 2 ^ k := by
  classical
  refine ⟨fun a b =>
    if h : a ≤ 2 ^ k ∧ b ≤ 2 ^ k ∧ a ≠ b then
      (let φ := Classical.choose (separation k a b h.1 h.2.1 h.2.2)
       if evalP PE (2 ^ k) (fun _ => a) φ = 2 ^ k then φ else .neg (sub φ (boolE k)))
    else .var 0, ?_⟩
  intro a b ha hb hab
  have hsep := Classical.choose_spec (separation k a b ha hb hab)
  set φ := Classical.choose (separation k a b ha hb hab)
  simp only [dif_pos (⟨ha, hb, hab⟩ : a ≤ 2 ^ k ∧ b ≤ 2 ^ k ∧ a ≠ b)]
  unfold Seps at hsep
  have hBv : ∀ c, c ≤ 2 ^ k → evalP PE (2 ^ k) (fun _ => c) (.neg (sub φ (boolE k))) =
      if evalP PE (2 ^ k) (fun _ => c) φ = 2 ^ k then 0 else 2 ^ k := by
    intro c hc
    show 2 ^ k - evalP PE (2 ^ k) (fun _ => c) (sub φ (boolE k)) = _
    rw [evalP_sub, eval_boolE (fun _ => evalP_le PE (fun _ => hc) φ)]
    split_ifs <;> omega
  by_cases h : evalP PE (2 ^ k) (fun _ => a) φ = 2 ^ k
  · rw [if_pos h]; exact ⟨h, fun h' => hsep ⟨fun _ => h', fun _ => h⟩⟩
  · rw [if_neg h, hBv a ha, hBv b hb, if_neg h]
    have hb' : evalP PE (2 ^ k) (fun _ => b) φ = 2 ^ k := by
      by_contra hb'; exact hsep ⟨fun h'' => absurd h'' h, fun h'' => absurd h'' hb'⟩
    rw [if_pos hb']; exact ⟨rfl, by omega⟩

/-- characteristic unary terms of M_{2^k}(∅) -/
lemma chars_empty (k : ℕ) : ∃ χ : ℕ → Fm, ∀ a, a ≤ 2 ^ k → ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ 2 ^ k) →
    evalP PE (2 ^ k) ρ (χ a) = if ρ 0 = a then 2 ^ k else 0 := by
  obtain ⟨f, hf⟩ := sepf_exists k
  have hn : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
  exact ⟨fun a => chiF (boolE k) f a (2 ^ k), fun a ha ρ hρ =>
    chars_of_sep hn (boolE k) (fun ρ hρ => eval_boolE hρ) f hf a ha hρ⟩

lemma or_bool {n b c : ℕ} (hn : 0 < n) (hb : IsBool n b) (hc : IsBool n c) :
    n - (n - impP PE n (n - b) (n - (n - c))) = if b = n ∨ c = n then n else 0 := by
  have h1 : IsBool n (n - b) := by rcases hb with rfl | rfl <;> simp [IsBool]
  have h2 : IsBool n (n - c) := by rcases hc with rfl | rfl <;> simp [IsBool]
  rw [m_bool hn h1 h2]
  rcases hb with hb | hb <;> rcases hc with hc | hc <;> rw [hb, hc] <;> split_ifs <;> omega

/-- the marked-pair indicator -/
def Mark (n a : ℕ) : Prop := 0 < a ∧ a < n - a ∧ a % 2 = (n - a) % 2 ∧ PG a (n - a)

/-- **the Goldbach implication is a term operation of M_{2^k}(∅)** -/
theorem goldbach_imp_term (k : ℕ) : ∃ φ : Fm, ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ 2 ^ k) →
    evalP PE (2 ^ k) ρ φ = impP PG (2 ^ k) (ρ 0) (ρ 1) := by
  classical
  set n := 2 ^ k with hndef
  have hn : 0 < n := Nat.pow_pos (by norm_num)
  obtain ⟨χ, hχ⟩ := chars_empty k
  let bot : Fm := mF (boolE k) (.neg (boolE k))
  let term : ℕ → Fm := fun a =>
    if Mark n a then mF (χ a) (ren (fun _ => 1) (χ (n - a))) else bot
  let cF : ℕ → Fm := fun j => Nat.rec (term 0) (fun j acc => orF acc (term (j + 1))) j
  have hbot : ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) → evalP PE n ρ bot = 0 := by
    intro ρ hρ
    show n - impP PE n (evalP PE n ρ (boolE k)) (n - (n - evalP PE n ρ (boolE k))) = 0
    rw [eval_boolE hρ]
    split_ifs
    · rw [Nat.sub_self, Nat.sub_zero, imp_n_left_le le_rfl, Nat.sub_self]
    · rw [impP_zero_left, Nat.sub_self]
  have hterm : ∀ a ρ, (∀ i, ρ i ≤ n) → evalP PE n ρ (term a) =
      if Mark n a ∧ ρ 0 = a ∧ ρ 1 = n - a then n else 0 := by
    intro a ρ hρ
    by_cases hm : Mark n a
    · simp only [term, if_pos hm]
      have ha : a ≤ n := by unfold Mark at hm; omega
      have h1 := hχ a ha ρ hρ
      have h2 : evalP PE n ρ (ren (fun _ => 1) (χ (n - a))) = if ρ 1 = n - a then n else 0 := by
        rw [evalP_ren, hχ (n - a) (by omega) (ρ ∘ fun _ => 1) (fun _ => hρ _)]; rfl
      show n - impP PE n (evalP PE n ρ (χ a)) (n - evalP PE n ρ (ren (fun _ => 1) (χ (n - a)))) = _
      rw [h1, h2, m_bool hn (bool_ite _) (bool_ite _)]
      split_ifs <;> simp_all
    · simp only [term, if_neg hm, hbot ρ hρ]; simp [hm]
  have hc : ∀ j ρ, (∀ i, ρ i ≤ n) → evalP PE n ρ (cF j) =
      if ∃ a ≤ j, Mark n a ∧ ρ 0 = a ∧ ρ 1 = n - a then n else 0 := by
    intro j ρ hρ
    induction j with
    | zero =>
      show evalP PE n ρ (term 0) = _
      rw [hterm 0 ρ hρ]
      congr 1; apply propext
      constructor
      · intro h; exact ⟨0, le_rfl, h⟩
      · rintro ⟨a, ha, h⟩; rw [show a = 0 by omega] at h; exact h
    | succ j ih =>
      show n - (n - impP PE n (n - evalP PE n ρ (cF j))
        (n - (n - evalP PE n ρ (term (j + 1))))) = _
      rw [ih, hterm (j + 1) ρ hρ, or_bool hn (bool_ite _) (bool_ite _)]
      congr 1; apply propext
      constructor
      · rintro (h | h)
        · by_contra hh; rw [if_neg (fun ⟨a, ha, h'⟩ => hh ⟨a, by omega, h'⟩)] at h; omega
        · by_contra hh; rw [if_neg (fun h' => hh ⟨j + 1, le_rfl, h'⟩)] at h; omega
      · rintro ⟨a, ha, h⟩
        rcases Nat.lt_or_ge a (j + 1) with hlt | hge
        · left; rw [if_pos ⟨a, by omega, h⟩]
        · right; rw [if_pos (by rw [show a = j + 1 by omega] at h; exact h)]
  refine ⟨.imp (.neg (cF n)) (.imp (.var 0) (.var 1)), fun ρ hρ => ?_⟩
  show impP PE n (n - evalP PE n ρ (cF n)) (impP PE n (ρ 0) (ρ 1)) = _
  rw [hc n ρ hρ]
  have h0 := hρ 0; have h1 := hρ 1
  by_cases hm : ∃ a ≤ n, Mark n a ∧ ρ 0 = a ∧ ρ 1 = n - a
  · rw [if_pos hm, Nat.sub_self, impP_zero_left]
    obtain ⟨a, -, ⟨ha0, hlt, hpar, hP⟩, e0, e1⟩ := hm
    unfold impP
    rw [e0, e1, if_pos ⟨ha0, hlt, by omega⟩, if_neg (by omega), if_pos (by omega),
      if_pos ⟨hpar, hP⟩]
  · rw [if_neg hm, Nat.sub_zero, imp_n_left_le (impP_le PE h0 h1)]
    rcases impP_cases (P := PG) n (ρ 0) (ρ 1) with h | ⟨hx0, hxy, hyn, hsum, hpar, hP, -, -⟩
    · exact h.symm
    · exfalso; apply hm
      exact ⟨ρ 0, h0, ⟨hx0, by omega, by rw [show n - ρ 0 = ρ 1 by omega]; exact hpar,
        by rw [show n - ρ 0 = ρ 1 by omega]; exact hP⟩, rfl, by omega⟩

end Barrier
