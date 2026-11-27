import LPT.Quasi

/-!
# From unary characteristic terms to the discriminator (any P)

* `m(u, w) = ~(u → ~w)` has `m(n, w) = w` and `m(u, n) = u`; on Booleans {0, n} it is AND.
* `disc_of_chars`: if for every a ≤ n there is a one-variable formula χₐ with
  χₐ(u) = n for u = a and 0 otherwise, then
  t(x, y, z) = m(χ(x, y) → z, ~χ(x, y) → x),  χ(x, y) = ⋁ₐ m(χₐ(x), χₐ(y)),
  is the ternary discriminator.  So Mₙ(P) is quasiprimal as soon as the characteristic
  functions of points are unary term operations.
-/

namespace Barrier
open Karpenko

variable {P : ℕ → ℕ → Prop} [DecidableRel P]

/-- renaming of variables -/
def ren (σ : ℕ → ℕ) : Fm → Fm
  | .var i => .var (σ i)
  | .neg a => .neg (ren σ a)
  | .imp a b => .imp (ren σ a) (ren σ b)

lemma evalP_ren (n : ℕ) (ρ σ : ℕ → ℕ) : ∀ φ, evalP P n ρ (ren σ φ) = evalP P n (ρ ∘ σ) φ
  | .var _ => rfl
  | .neg a => by simp only [ren, evalP, evalP_ren n ρ σ a]
  | .imp a b => by simp only [ren, evalP, evalP_ren n ρ σ a, evalP_ren n ρ σ b]

def mF (u w : Fm) : Fm := .neg (.imp u (.neg w))
def orF (u w : Fm) : Fm := .neg (mF (.neg u) (.neg w))

lemma imp_n_left_le {n z : ℕ} (hz : z ≤ n) : impP P n n z = z := by
  unfold impP; split_ifs <;> omega

lemma m_left {n w : ℕ} (hw : w ≤ n) : n - impP P n n (n - w) = w := by
  rw [imp_n_left_le (by omega)]; omega

lemma m_right {n u : ℕ} (hu : u ≤ n) : n - impP P n u (n - n) = u := by
  rw [Nat.sub_self]
  rcases Nat.eq_zero_or_pos u with rfl | h
  · rw [impP_zero_left]; omega
  · rw [imp_zero_right h hu]; omega

def IsBool (n b : ℕ) : Prop := b = 0 ∨ b = n

lemma m_bool {n b c : ℕ} (hn : 0 < n) (hb : IsBool n b) (hc : IsBool n c) :
    n - impP P n b (n - c) = if b = n ∧ c = n then n else 0 := by
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · rw [impP_zero_left]; simp
  · rw [impP_zero_left]; simp
  · rw [Nat.sub_zero, imp_n_left_le le_rfl]; simp
  · rw [m_right le_rfl]; simp

section
variable {n : ℕ} (hn : 0 < n) (χ : ℕ → Fm)
  (hχ : ∀ a ρ, (∀ i, ρ i ≤ n) → evalP P n ρ (χ a) = if ρ 0 = a then n else 0)
include hn hχ

/-- the pair term m(χₐ(x), χₐ(y)) -/
def pairF (χ : ℕ → Fm) (a : ℕ) : Fm := mF (χ a) (ren (fun _ => 1) (χ a))

lemma eval_pair (a : ℕ) {ρ : ℕ → ℕ} (hρ : ∀ i, ρ i ≤ n) :
    evalP P n ρ (pairF χ a) = if ρ 0 = a ∧ ρ 1 = a then n else 0 := by
  have h1 := hχ a ρ hρ
  have h2 : evalP P n ρ (ren (fun _ => 1) (χ a)) = if ρ 1 = a then n else 0 := by
    rw [evalP_ren, hχ a (ρ ∘ fun _ => 1) (fun i => hρ _)]; rfl
  show n - impP P n (evalP P n ρ (χ a)) (n - evalP P n ρ (ren (fun _ => 1) (χ a))) = _
  rw [h1, h2, m_bool hn (by split_ifs <;> simp [IsBool]) (by split_ifs <;> simp [IsBool])]
  split_ifs <;> simp_all <;> omega

def eqF (χ : ℕ → Fm) : ℕ → Fm
  | 0 => pairF χ 0
  | a + 1 => orF (eqF χ a) (pairF χ (a + 1))

lemma eval_eq (a : ℕ) {ρ : ℕ → ℕ} (hρ : ∀ i, ρ i ≤ n) :
    evalP P n ρ (eqF χ a) = if ρ 0 = ρ 1 ∧ ρ 0 ≤ a then n else 0 := by
  induction a with
  | zero =>
    rw [eqF, eval_pair hn χ hχ 0 hρ]
    by_cases h : ρ 0 = 0 <;> by_cases h' : ρ 1 = 0 <;> simp [h, h'] <;> omega
  | succ a ih =>
    show n - (n - impP P n (n - evalP P n ρ (eqF χ a))
      (n - (n - evalP P n ρ (pairF χ (a + 1))))) = _
    rw [ih, eval_pair hn χ hχ (a + 1) hρ]
    have hb1 : IsBool n (n - if ρ 0 = ρ 1 ∧ ρ 0 ≤ a then n else 0) := by
      split_ifs <;> simp [IsBool]
    have hb2 : IsBool n (n - if ρ 0 = a + 1 ∧ ρ 1 = a + 1 then n else 0) := by
      split_ifs <;> simp [IsBool]
    rw [show n - (n - if ρ 0 = a + 1 ∧ ρ 1 = a + 1 then n else 0)
        = (if ρ 0 = a + 1 ∧ ρ 1 = a + 1 then n else 0) by split_ifs <;> omega]
    have hb2' : IsBool n (if ρ 0 = a + 1 ∧ ρ 1 = a + 1 then n else 0) := by
      split_ifs <;> simp [IsBool]
    have key : n - impP P n (n - if ρ 0 = ρ 1 ∧ ρ 0 ≤ a then n else 0)
        (if ρ 0 = a + 1 ∧ ρ 1 = a + 1 then n else 0) =
        n - impP P n (n - if ρ 0 = ρ 1 ∧ ρ 0 ≤ a then n else 0)
          (n - (n - if ρ 0 = a + 1 ∧ ρ 1 = a + 1 then n else 0)) := by
      congr 2; split_ifs <;> omega
    rw [key, m_bool hn hb1 (by rcases hb2' with h | h <;> rw [h] <;> simp [IsBool])]
    by_cases e1 : ρ 0 = ρ 1 ∧ ρ 0 ≤ a <;> by_cases e2 : ρ 0 = a + 1 ∧ ρ 1 = a + 1 <;>
      simp only [e1, e2, and_self, if_true, if_false, and_true, and_false, true_and,
        false_and, Nat.sub_zero, Nat.sub_self] <;>
      split_ifs <;> first | omega | (exfalso; omega) | skip

/-- the discriminator -/
def discF (χ : ℕ → Fm) (n : ℕ) : Fm :=
  mF (.imp (eqF χ n) (.var 2)) (.imp (.neg (eqF χ n)) (.var 0))

/-- **characteristic unary terms give the discriminator** -/
theorem disc_of_chars : IsDisc P n (discF χ n) := by
  intro ρ hρ
  have hE := eval_eq hn χ hχ n hρ
  have h0 := hρ 0; have h2 := hρ 2
  show n - impP P n (impP P n (evalP P n ρ (eqF χ n)) (ρ 2))
    (n - impP P n (n - evalP P n ρ (eqF χ n)) (ρ 0)) = _
  rw [hE]
  by_cases h : ρ 0 = ρ 1
  · rw [if_pos ⟨h, h0⟩, if_pos h, imp_n_left_le h2, Nat.sub_self, impP_zero_left,
      m_right h2]
  · rw [if_neg (fun h' => h h'.1), if_neg h, impP_zero_left, Nat.sub_zero,
      imp_n_left_le h0, m_left h0]

end

end Barrier

/-! ## The Booleanizer for n = 2ᵏ (Goldbach predicate): B(u) = ~g²ᵏ(~u) -/

namespace Barrier
open Karpenko

/-- g iterated on a formula -/
def gAt (φ : Fm) : ℕ → Fm
  | 0 => φ
  | j + 1 => .imp (.neg (gAt φ j)) (gAt φ j)

lemma eval_gAt (n : ℕ) (ρ : ℕ → ℕ) (φ : Fm) :
    ∀ j, evalP PG n ρ (gAt φ j) = (gv n)^[j] (evalP PG n ρ φ)
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', ← eval_gAt n ρ φ j]
    rfl

lemma gv_iter_pos {n k x : ℕ} (hn : n = 2 ^ k) (hx0 : 0 < x) (hxn : x ≤ n) :
    (gv n)^[2 * k] x = n := by
  rcases Q_iter hn hx0 hxn k le_rfl with h | ⟨hd, h0, hlt⟩
  · exact h
  · exfalso
    subst hn
    have := Nat.le_of_dvd h0 hd
    omega

lemma gv_iter_zero {n : ℕ} (hn : 0 < n) : ∀ j, (gv n)^[j] 0 = 0
  | 0 => rfl
  | j + 1 => by rw [Function.iterate_succ_apply', gv_iter_zero hn j, gv_zero hn]

/-- the Booleanizer formula -/
def boolF (k : ℕ) : Fm := .neg (gAt (.neg (.var 0)) (2 * k))

/-- **B(u) = n if u = n, else 0** (n = 2ᵏ, Goldbach predicate) -/
theorem eval_boolF {k : ℕ} {ρ : ℕ → ℕ} (hρ : ρ 0 ≤ 2 ^ k) :
    evalP PG (2 ^ k) ρ (boolF k) = if ρ 0 = 2 ^ k then 2 ^ k else 0 := by
  have hn : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
  show 2 ^ k - evalP PG (2 ^ k) ρ (gAt (.neg (.var 0)) (2 * k)) = _
  rw [eval_gAt]
  show 2 ^ k - (gv (2 ^ k))^[2 * k] (2 ^ k - ρ 0) = _
  by_cases h : ρ 0 = 2 ^ k
  · rw [if_pos h, h, Nat.sub_self, gv_iter_zero hn]; rfl
  · rw [if_neg h, gv_iter_pos rfl (by omega) (by omega), Nat.sub_self]

end Barrier

/-! ## Separation ⇒ characteristic terms ⇒ discriminator -/

namespace Barrier
open Karpenko

variable {P : ℕ → ℕ → Prop} [DecidableRel P]

/-- substitute ψ for every variable -/
def sub (ψ : Fm) : Fm → Fm
  | .var _ => ψ
  | .neg a => .neg (sub ψ a)
  | .imp a b => .imp (sub ψ a) (sub ψ b)

lemma evalP_sub (n : ℕ) (ρ : ℕ → ℕ) (ψ : Fm) :
    ∀ φ, evalP P n ρ (sub ψ φ) = evalP P n (fun _ => evalP P n ρ ψ) φ
  | .var _ => rfl
  | .neg a => by simp only [sub, evalP, evalP_sub n ρ ψ a]
  | .imp a b => by simp only [sub, evalP, evalP_sub n ρ ψ a, evalP_sub n ρ ψ b]

lemma bool_ite {n : ℕ} (c : Prop) [Decidable c] : IsBool n (if c then n else 0) := by
  split_ifs <;> simp [IsBool]

section
variable {n : ℕ} (hn : 0 < n) (B : Fm)
  (hB : ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) → evalP P n ρ B = if ρ 0 = n then n else 0)
  (f : ℕ → ℕ → Fm)
  (hf : ∀ a b, a ≤ n → b ≤ n → a ≠ b →
    evalP P n (fun _ => a) (f a b) = n ∧ evalP P n (fun _ => b) (f a b) ≠ n)
include hn hB hf

lemma eval_B_sub {ψ : Fm} {ρ : ℕ → ℕ} (hρ : ∀ i, ρ i ≤ n) :
    evalP P n ρ (sub ψ B) = if evalP P n ρ ψ = n then n else 0 := by
  rw [evalP_sub, hB _ (fun _ => evalP_le P hρ ψ)]

lemma eval_top {ρ : ℕ → ℕ} (hρ : ∀ i, ρ i ≤ n) : evalP P n ρ (orF B (.neg B)) = n := by
  show n - (n - impP P n (n - evalP P n ρ B) (n - (n - (n - evalP P n ρ B)))) = n
  rw [hB ρ hρ]
  by_cases h : ρ 0 = n
  · rw [if_pos h, Nat.sub_self, Nat.sub_zero, Nat.sub_self, impP_zero_left]; simp
  · rw [if_neg h, Nat.sub_zero, Nat.sub_self, Nat.sub_zero, imp_n_left_le le_rfl]; simp

lemma eval_bot {ρ : ℕ → ℕ} (hρ : ∀ i, ρ i ≤ n) : evalP P n ρ (mF B (.neg B)) = 0 := by
  show n - impP P n (evalP P n ρ B) (n - (n - evalP P n ρ B)) = 0
  rw [hB ρ hρ]
  by_cases h : ρ 0 = n
  · rw [if_pos h, Nat.sub_self, Nat.sub_zero, imp_n_left_le le_rfl, Nat.sub_self]
  · rw [if_neg h, impP_zero_left, Nat.sub_self]

/-- the factor for b: B(f a b) with all variables identified, or ⊤ when b = a -/
def factF (B : Fm) (f : ℕ → ℕ → Fm) (a b : ℕ) : Fm :=
  if b = a then orF B (.neg B) else sub (sub (.var 0) (f a b)) B

lemma eval_fact (a b : ℕ) {ρ : ℕ → ℕ} (hρ : ∀ i, ρ i ≤ n) :
    evalP P n ρ (factF B f a b) =
      if b = a ∨ evalP P n (fun _ => ρ 0) (f a b) = n then n else 0 := by
  unfold factF
  by_cases h : b = a
  · rw [if_pos h, eval_top hn B hB f hf hρ, if_pos (Or.inl h)]
  · rw [if_neg h, eval_B_sub hn B hB f hf hρ, evalP_sub]
    change (if evalP P n (fun _ => ρ 0) (f a b) = n then n else 0) = _
    by_cases h' : evalP P n (fun _ => ρ 0) (f a b) = n
    · rw [if_pos h', if_pos (Or.inr h')]
    · rw [if_neg h', if_neg (by tauto)]

/-- χₐ = ⋀_{b ≤ j} factor b -/
def chiF (B : Fm) (f : ℕ → ℕ → Fm) (a : ℕ) : ℕ → Fm
  | 0 => factF B f a 0
  | j + 1 => mF (chiF B f a j) (factF B f a (j + 1))

lemma eval_chi (a : ℕ) {ρ : ℕ → ℕ} (hρ : ∀ i, ρ i ≤ n) : ∀ j,
    evalP P n ρ (chiF B f a j) =
      if ∀ c ≤ j, c = a ∨ evalP P n (fun _ => ρ 0) (f a c) = n then n else 0
  | 0 => by
    rw [chiF, eval_fact hn B hB f hf a 0 hρ]
    congr 1
    apply propext; constructor
    · intro h c hc; rw [show c = 0 by omega]; exact h
    · intro h; exact h 0 le_rfl
  | j + 1 => by
    show n - impP P n (evalP P n ρ (chiF B f a j)) (n - evalP P n ρ (factF B f a (j + 1))) = _
    rw [eval_chi a hρ j, eval_fact hn B hB f hf a (j + 1) hρ, m_bool hn (bool_ite _) (bool_ite _)]
    congr 1
    apply propext
    constructor
    · rintro ⟨h1, h2⟩ c hc
      rcases Nat.lt_or_ge c (j + 1) with h | h
      · have := (show (∀ c ≤ j, c = a ∨ _) from by
          by_contra hh; rw [if_neg hh] at h1; omega) c (by omega)
        exact this
      · rw [show c = j + 1 by omega]
        by_contra hh; rw [if_neg hh] at h2; omega
    · intro h
      exact ⟨by rw [if_pos (fun c hc => h c (by omega))],
        by rw [if_pos (h (j + 1) le_rfl)]⟩

/-- **separation ⇒ characteristic unary terms** -/
theorem chars_of_sep (a : ℕ) (ha : a ≤ n) {ρ : ℕ → ℕ} (hρ : ∀ i, ρ i ≤ n) :
    evalP P n ρ (chiF B f a n) = if ρ 0 = a then n else 0 := by
  rw [eval_chi hn B hB f hf a hρ n]
  by_cases h : ρ 0 = a
  · rw [if_pos h, if_pos]
    intro c hc
    by_cases hca : c = a
    · exact Or.inl hca
    · right; rw [h]; exact (hf a c ha hc (Ne.symm hca)).1
  · rw [if_neg h, if_neg]
    intro hall
    rcases hall (ρ 0) (hρ 0) with h' | h'
    · exact h h'
    · exact (hf a (ρ 0) ha (hρ 0) (Ne.symm h)).2 h'

/-- **separation + Booleanizer ⇒ quasiprimal** -/
theorem quasi_of_sep : ∃ φ, IsDisc P n φ := by
  classical
  let χ : ℕ → Fm := fun a => if a ≤ n then chiF B f a n else mF B (.neg B)
  refine ⟨discF χ n, disc_of_chars hn χ ?_⟩
  intro a ρ hρ
  by_cases ha : a ≤ n
  · simp only [χ, if_pos ha]; exact chars_of_sep hn B hB f hf a ha hρ
  · simp only [χ, if_neg ha]
    rw [eval_bot hn B hB f hf hρ, if_neg]; have := hρ 0; omega

end

end Barrier
