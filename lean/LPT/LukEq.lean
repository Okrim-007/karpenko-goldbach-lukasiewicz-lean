import LPT.SepG

/-!
# Term-equivalence with the Łukasiewicz chain

* Part A: `empty_imp_luk_term` — for every n ≥ 1, the implication of M_n(∅) is a term operation
  of the Łukasiewicz chain Ł_{n+1} (signature ~, →Ł).
* Part B: `luk_imp_empty_term` — for n = 2ᵏ, →Ł is a term operation of M_{2^k}(∅).
Together with `goldbach_imp_term` / `empty_imp_term`: M_{2^k}(G), M_{2^k}(∅) and Ł_{2^k+1} have
the same clone.
-/

namespace Barrier
open Karpenko

/-! ## Part A: inside Łukasiewicz -/

def impL (n x y : ℕ) : ℕ := min n (n - x + y)

def evalL (n : ℕ) (ρ : ℕ → ℕ) : Fm → ℕ
  | .var i => ρ i
  | .neg a => n - evalL n ρ a
  | .imp a b => impL n (evalL n ρ a) (evalL n ρ b)

lemma evalL_le {n : ℕ} {ρ : ℕ → ℕ} (hρ : ∀ i, ρ i ≤ n) : ∀ φ, evalL n ρ φ ≤ n
  | .var i => hρ i
  | .neg _ => by simp only [evalL]; omega
  | .imp _ _ => by simp only [evalL, impL]; omega

lemma evalL_sub (n : ℕ) (ρ : ℕ → ℕ) (ψ : Fm) :
    ∀ φ, evalL n ρ (sub ψ φ) = evalL n (fun _ => evalL n ρ ψ) φ
  | .var _ => rfl
  | .neg a => by simp only [sub, evalL, evalL_sub n ρ ψ a]
  | .imp a b => by simp only [sub, evalL, evalL_sub n ρ ψ a, evalL_sub n ρ ψ b]

/-- s(u) = ~(u → ~u) = max(0, 2u − n), iterated -/
def sAt (φ : Fm) : ℕ → Fm
  | 0 => φ
  | j + 1 => .neg (.imp (sAt φ j) (.neg (sAt φ j)))

lemma eval_sAt (n : ℕ) (ρ : ℕ → ℕ) (φ : Fm) (hφ : evalL n ρ φ ≤ n) :
    ∀ j, n - evalL n ρ (sAt φ j) = min n (2 ^ j * (n - evalL n ρ φ))
  | 0 => by simp [sAt]
  | j + 1 => by
    have ih := eval_sAt n ρ φ hφ j
    show n - (n - impL n (evalL n ρ (sAt φ j)) (n - evalL n ρ (sAt φ j))) = _
    unfold impL
    have hle : evalL n ρ (sAt φ j) ≤ n := by
      clear ih; induction j with
      | zero => exact hφ
      | succ j _ => show n - _ ≤ n; omega
    rw [pow_succ]
    rcases Nat.lt_or_ge (2 ^ j * (n - evalL n ρ φ)) n with h | h
    · rw [min_eq_right h.le] at ih
      have : 2 ^ j * 2 * (n - evalL n ρ φ) = 2 * (2 ^ j * (n - evalL n ρ φ)) := by ring
      rw [this]; omega
    · rw [min_eq_left h] at ih
      have : 2 ^ j * 2 * (n - evalL n ρ φ) = 2 * (2 ^ j * (n - evalL n ρ φ)) := by ring
      rw [this]; omega

/-- the Łukasiewicz Booleanizer B(u) = [u = n]·n -/
def boolL (n : ℕ) : Fm := sAt (.var 0) n

lemma eval_boolL {n : ℕ} {ρ : ℕ → ℕ} (hρ : ρ 0 ≤ n) :
    evalL n ρ (boolL n) = if ρ 0 = n then n else 0 := by
  have h := eval_sAt n ρ (.var 0) hρ n
  have hle : evalL n ρ (boolL n) ≤ n := by
    unfold boolL
    rcases n with _ | m
    · exact hρ
    · show (m + 1) - _ ≤ m + 1; omega
  simp only [evalL] at h
  have hp : n < 2 ^ n := Nat.lt_two_pow_self
  split_ifs with h0
  · rw [h0, Nat.sub_self, mul_zero, min_eq_right (Nat.zero_le _)] at h
    unfold boolL at hle ⊢; omega
  · have : n ≤ 2 ^ n * (n - ρ 0) := by
      have : 1 ≤ n - ρ 0 := by omega
      nlinarith
    rw [min_eq_left this] at h
    unfold boolL at hle ⊢; omega


section luk
variable {n : ℕ}

lemma impL_n_left {z : ℕ} (hz : z ≤ n) : impL n n z = z := by unfold impL; omega
lemma impL_zero_left (y : ℕ) : impL n 0 y = n := by unfold impL; omega
lemma impL_zero_right {u : ℕ} (hu : u ≤ n) : impL n u 0 = n - u := by unfold impL; omega
lemma impL_eq_n {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) : impL n a b = n ↔ a ≤ b := by
  unfold impL; omega

/-- Boolean test: B(φ) -/
def BT (n : ℕ) (φ : Fm) : Fm := sub φ (boolL n)

lemma eval_BT {ρ : ℕ → ℕ} (hρ : ∀ i, ρ i ≤ n) (φ : Fm) :
    evalL n ρ (BT n φ) = if evalL n ρ φ = n then n else 0 := by
  unfold BT; rw [evalL_sub, eval_boolL (evalL_le hρ φ)]

/-- m(u, w) = ~(u → ~w) -/
lemma eval_m (ρ : ℕ → ℕ) (u w : Fm) :
    evalL n ρ (mF u w) = n - impL n (evalL n ρ u) (n - evalL n ρ w) := rfl

lemma mL_bool {b c : ℕ} (hb : b = 0 ∨ b = n) (hc : c = 0 ∨ c = n) :
    n - impL n b (n - c) = if b = n ∧ c = n then n else 0 := by
  unfold impL; rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> split_ifs <;> omega

/-- selection: c = n ↦ u, c = 0 ↦ w -/
def selF (c u w : Fm) : Fm := mF (.imp (.neg c) w) (.imp c u)

lemma eval_sel {ρ : ℕ → ℕ} (hρ : ∀ i, ρ i ≤ n) (c u w : Fm)
    (hc : evalL n ρ c = 0 ∨ evalL n ρ c = n) :
    evalL n ρ (selF c u w) = if evalL n ρ c = n then evalL n ρ u else evalL n ρ w := by
  have hu := evalL_le hρ u; have hw := evalL_le hρ w
  show n - impL n (impL n (n - evalL n ρ c) (evalL n ρ w))
    (n - impL n (evalL n ρ c) (evalL n ρ u)) = _
  unfold impL
  rcases hc with h | h <;> rw [h] <;> split_ifs <;> omega

end luk

lemma ite_n_eq {n : ℕ} (hn : 0 < n) (c : Prop) [Decidable c] :
    (if c then n else 0) = n ↔ c := by split_ifs <;> simp_all; omega

lemma and_ite {n : ℕ} (hn : 0 < n) (c d : Prop) [Decidable c] [Decidable d] :
    n - impL n (if c then n else 0) (n - if d then n else 0) = if c ∧ d then n else 0 := by
  unfold impL
  by_cases hc : c <;> by_cases hd : d <;> simp [hc, hd] <;> omega

/-- **the implication of M_n(∅) is a term operation of Ł_{n+1}** (every n) -/
theorem empty_imp_luk_term (n : ℕ) : ∃ φ : Fm, ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) →
    evalL n ρ φ = impP PE n (ρ 0) (ρ 1) := by
  let X : Fm := .var 0
  let Y : Fm := .var 1
  let A : Fm := mF (BT n (.imp X Y)) (mF (.neg (BT n (.neg X))) (.neg (BT n Y)))
  let L : Fm := mF (mF (BT n (.imp X Y)) (BT n (.imp Y X)))
    (mF (BT n (.imp X (.neg X))) (BT n (.imp (.neg X) X)))
  let S : Fm := BT n (.imp Y (.neg X))
  let MAX : Fm := .imp (.imp X Y) Y
  let MIN : Fm := .neg (.imp (.imp (.neg X) (.neg Y)) (.neg Y))
  refine ⟨selF A (selF L (.imp X Y) (selF S MIN MAX)) (.imp X Y), fun ρ hρ => ?_⟩
  have hx := hρ 0; have hy := hρ 1
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    have := evalL_le hρ (selF A (selF L (.imp X Y) (selF S MIN MAX)) (.imp X Y))
    unfold impP PE; split_ifs <;> omega
  set x := ρ 0 with hxdef
  set y := ρ 1 with hydef
  have bt : ∀ φ : Fm, evalL n ρ (BT n φ) = if evalL n ρ φ = n then n else 0 := eval_BT hρ
  have bxy : evalL n ρ (BT n (.imp X Y)) = if x ≤ y then n else 0 := by
    rw [bt]; exact if_congr (impL_eq_n hx hy) rfl rfl
  have byx : evalL n ρ (BT n (.imp Y X)) = if y ≤ x then n else 0 := by
    rw [bt]; exact if_congr (impL_eq_n hy hx) rfl rfl
  have bxn : evalL n ρ (BT n (.imp X (.neg X))) = if x ≤ n - x then n else 0 := by
    rw [bt]; exact if_congr (impL_eq_n hx (evalL_le hρ _)) rfl rfl
  have bnx : evalL n ρ (BT n (.imp (.neg X) X)) = if n - x ≤ x then n else 0 := by
    rw [bt]; exact if_congr (impL_eq_n (evalL_le hρ _) hx) rfl rfl
  have byn : evalL n ρ (BT n (.imp Y (.neg X))) = if y ≤ n - x then n else 0 := by
    rw [bt]; exact if_congr (impL_eq_n hy (evalL_le hρ _)) rfl rfl
  have b0 : evalL n ρ (.neg (BT n (.neg X))) = if ¬ x = 0 then n else 0 := by
    show n - _ = _; rw [bt]; show n - (if n - x = n then n else 0) = _
    by_cases h : x = 0
    · rw [if_pos (by omega : n - x = n), if_neg (by tauto)]; omega
    · rw [if_neg (by omega : ¬ n - x = n), if_pos h]; omega
  have bn : evalL n ρ (.neg (BT n Y)) = if ¬ y = n then n else 0 := by
    show n - _ = _; rw [bt]; show n - (if y = n then n else 0) = _
    by_cases h : y = n <;> simp [h]
  have vA : evalL n ρ A = if x ≤ y ∧ (¬ x = 0 ∧ ¬ y = n) then n else 0 := by
    simp only [A, eval_m]; rw [b0, bn, and_ite hn, bxy, and_ite hn]
  have vL : evalL n ρ L = if (x ≤ y ∧ y ≤ x) ∧ (x ≤ n - x ∧ n - x ≤ x) then n else 0 := by
    simp only [L, eval_m]; rw [bxy, byx, and_ite hn, bxn, bnx, and_ite hn, and_ite hn]
  have vS : evalL n ρ S = if y ≤ n - x then n else 0 := byn
  have vMAX : evalL n ρ MAX = max x y := by
    show impL n (impL n x y) y = _; unfold impL; omega
  have vMIN : evalL n ρ MIN = min x y := by
    show n - impL n (impL n (n - x) (n - y)) (n - y) = _; unfold impL; omega
  have vXY : evalL n ρ (.imp X Y) = impL n x y := rfl
  have isb : ∀ (c : Prop) [Decidable c], (if c then n else 0) = 0 ∨ (if c then n else 0) = n :=
    fun c _ => by split_ifs <;> simp
  rw [eval_sel hρ _ _ _ (vA ▸ isb _), vA, eval_sel hρ _ _ _ (vL ▸ isb _), vL,
    eval_sel hρ _ _ _ (vS ▸ isb _), vS, vMAX, vMIN, vXY]
  simp only [ite_n_eq hn]
  by_cases c1 : x ≤ y ∧ ¬ x = 0 ∧ ¬ y = n
  · rw [if_pos c1]
    by_cases c2 : (x ≤ y ∧ y ≤ x) ∧ x ≤ n - x ∧ n - x ≤ x
    · rw [if_pos c2]; unfold impL impP PE; split_ifs <;> omega
    · rw [if_neg c2]
      by_cases c3 : y ≤ n - x
      · rw [if_pos c3]; unfold impP PE; simp only [min_def]
        split_ifs <;> first | omega | (exfalso; tauto)
      · rw [if_neg c3]; unfold impP PE; simp only [max_def]
        split_ifs <;> first | omega | (exfalso; tauto)
  · rw [if_neg c1]; unfold impL impP PE; split_ifs <;> omega


/-! ## Part B: →Ł inside M_{2^k}(∅) -/

/-- Boolean disjunction over 0..j -/
def orFold (F : ℕ → Fm) : ℕ → Fm
  | 0 => F 0
  | j + 1 => orF (orFold F j) (F (j + 1))

lemma eval_orFold {P : ℕ → ℕ → Prop} [DecidableRel P] {n : ℕ} (hn : 0 < n) {ρ : ℕ → ℕ}
    (F : ℕ → Fm) (Q : ℕ → Prop) [DecidablePred Q] (J : ℕ)
    (hF : ∀ i, i ≤ J → evalP P n ρ (F i) = if Q i then n else 0) :
    ∀ j, j ≤ J → evalP P n ρ (orFold F j) = if ∃ i ≤ j, Q i then n else 0 := by
  intro j
  induction j with
  | zero =>
    intro hj
    rw [orFold, hF 0 hj]
    congr 1; apply propext
    exact ⟨fun h => ⟨0, le_rfl, h⟩, fun ⟨i, hi, h⟩ => by rwa [show i = 0 by omega] at h⟩
  | succ j ih =>
    intro hj
    show n - (n - impP P n (n - evalP P n ρ (orFold F j))
      (n - (n - evalP P n ρ (F (j + 1))))) = _
    rw [ih (by omega), hF (j + 1) hj, or_boolP hn (bool_ite _) (bool_ite _)]
    congr 1; apply propext
    constructor
    · rintro (h | h)
      · by_contra hh; rw [if_neg (fun ⟨i, hi, h'⟩ => hh ⟨i, by omega, h'⟩)] at h; omega
      · by_contra hh; rw [if_neg (fun h' => hh ⟨j + 1, le_rfl, h'⟩)] at h; omega
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_or_ge i (j + 1) with hlt | hge
      · left; rw [if_pos ⟨i, by omega, h⟩]
      · right; rw [if_pos (by rw [show i = j + 1 by omega] at h; exact h)]

/-- **→Ł is a term operation of M_{2^k}(∅)** -/
theorem luk_imp_empty_term (k : ℕ) : ∃ φ : Fm, ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ 2 ^ k) →
    evalP PE (2 ^ k) ρ φ = impL (2 ^ k) (ρ 0) (ρ 1) := by
  classical
  set n := 2 ^ k with hndef
  have hn : 0 < n := Nat.pow_pos (by norm_num)
  obtain ⟨χ, hχ⟩ := chars_empty k
  let bot : Fm := mF (boolE k) (.neg (boolE k))
  have hbot : ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) → evalP PE n ρ bot = 0 := by
    intro ρ hρ
    show n - impP PE n (evalP PE n ρ (boolE k)) (n - (n - evalP PE n ρ (boolE k))) = 0
    rw [eval_boolE hρ]
    split_ifs
    · rw [Nat.sub_self, Nat.sub_zero, imp_n_left_le le_rfl, Nat.sub_self]
    · rw [impP_zero_left, Nat.sub_self]
  let Ya : ℕ → Fm := fun a => orFold (fun b => if a ≤ b then ren (fun _ => 1) (χ b) else bot) n
  let C : Fm := orFold (fun a => mF (χ a) (Ya a)) n
  refine ⟨.imp (.neg C) (.imp (.var 0) (.var 1)), fun ρ hρ => ?_⟩
  have h0 := hρ 0; have h1 := hρ 1
  have hYa : ∀ a, evalP PE n ρ (Ya a) = if ∃ b ≤ n, a ≤ b ∧ ρ 1 = b then n else 0 := by
    intro a
    refine eval_orFold hn _ (fun b => a ≤ b ∧ ρ 1 = b) n ?_ n le_rfl
    intro b hb
    by_cases hab : a ≤ b
    · simp only [if_pos hab]
      rw [evalP_ren, hχ b hb (ρ ∘ fun _ => 1) (fun _ => hρ _)]
      simp [hab, hndef]
    · simp only [if_neg hab, hbot ρ hρ]; simp [hab]
  have hC : evalP PE n ρ C = if ∃ a ≤ n, ρ 0 = a ∧ ∃ b ≤ n, a ≤ b ∧ ρ 1 = b then n else 0 := by
    refine eval_orFold hn _ (fun a => ρ 0 = a ∧ ∃ b ≤ n, a ≤ b ∧ ρ 1 = b) n ?_ n le_rfl
    intro a ha
    show n - impP PE n (evalP PE n ρ (χ a)) (n - evalP PE n ρ (Ya a)) = _
    rw [hχ a ha ρ hρ, hYa a, m_bool hn (bool_ite _) (bool_ite _)]
    simp only [ite_n_eq hn]
  have hC' : evalP PE n ρ C = if ρ 0 ≤ ρ 1 then n else 0 := by
    rw [hC]; congr 1; apply propext
    constructor
    · rintro ⟨a, -, rfl, b, -, hab, rfl⟩; exact hab
    · intro h; exact ⟨ρ 0, h0, rfl, ρ 1, h1, h, rfl⟩
  show impP PE n (n - evalP PE n ρ C) (impP PE n (ρ 0) (ρ 1)) = _
  rw [hC']
  by_cases h : ρ 0 ≤ ρ 1
  · rw [if_pos h, Nat.sub_self, impP_zero_left]; unfold impL; omega
  · rw [if_neg h, Nat.sub_zero, imp_n_left_le (impP_le PE h0 h1)]
    unfold impP PE impL; split_ifs <;> omega

end Barrier
