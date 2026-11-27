import Mathlib

/-!
# Karpenko's "Goldbach matrix" (Łukasiewicz's Logics and Prime Numbers, §VII.5)

Matrix ⟨{0,…,n}, ~, →G, {n}⟩ with ~x = n − x and the *natural* Goldbach reading of →G:
the even-numbers implication of §VII.3, except that x → ~x takes the designated value n
only when x and ~x are both prime.

**Theorem (`no_tautology`).** If n = d·m with d ≥ 1 and m odd, m ≥ 3 — i.e. whenever n ≥ 3
is not a power of 2 — the matrix has no tautology at all.  The proof never mentions
Goldbach: the set S = {x : 0 < x < n, d ∣ x} is closed under ~ and →G and omits n.
Hence existence of tautologies cannot encode Goldbach's conjecture in this matrix.
-/

namespace Karpenko

/-- Natural Goldbach reading of Karpenko's →G on V = {0,…,n}. -/
def impG (n x y : ℕ) : ℕ :=
  if 0 < x ∧ x < y ∧ y < n then
    if x + y < n then x                                                        -- (i)
    else if x + y = n then
      (if x % 2 = y % 2 ∧ x.Prime ∧ y.Prime then n else x)                     -- (ii)
    else y                                                                     -- (iii)
  else if 0 < x ∧ x = y ∧ y < n ∧ x + y ≠ n then y                             -- (iv)
  else if x ≤ y then n else n - x + y                                          -- (v) Łukasiewicz

/-- Formulas in ~ and →. -/
inductive Fm
  | var : ℕ → Fm
  | neg : Fm → Fm
  | imp : Fm → Fm → Fm

def Fm.eval (n : ℕ) (ρ : ℕ → ℕ) : Fm → ℕ
  | .var i => ρ i
  | .neg a => n - a.eval n ρ
  | .imp a b => impG n (a.eval n ρ) (b.eval n ρ)

/-- φ is a tautology: it takes the designated value n under every valuation into {0,…,n}. -/
def Tautology (n : ℕ) (φ : Fm) : Prop := ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) → φ.eval n ρ = n

/-- The blocking set S = {x : 0 < x < n, d ∣ x}. -/
def InS (n d x : ℕ) : Prop := 0 < x ∧ x < n ∧ d ∣ x

section
variable {n d m : ℕ} (hn : n = d * m) (hm : Odd m) (hd : 1 ≤ d)
include hn hm hd

/-- The "liar" value n/2 is never in S. -/
lemma no_half {x : ℕ} (hx : InS n d x) : x + x ≠ n := by
  intro h
  obtain ⟨_, _, k, rfl⟩ := hx
  have h2 : d * (2 * k) = d * m := by rw [← hn, ← h]; ring
  have := Nat.eq_of_mul_eq_mul_left (by omega) h2
  obtain ⟨j, hj⟩ := hm
  omega

lemma dvd_n : d ∣ n := by rw [hn]; exact dvd_mul_right d m

lemma neg_mem {x : ℕ} (hx : InS n d x) : InS n d (n - x) := by
  obtain ⟨h0, hlt, hdx⟩ := hx
  exact ⟨by omega, by omega, Nat.dvd_sub (dvd_n hn hm hd) hdx⟩

lemma imp_mem {x y : ℕ} (hx : InS n d x) (hy : InS n d y) : InS n d (impG n x y) := by
  have hhx := no_half hn hm hd hx
  have hdn := dvd_n hn hm hd
  obtain ⟨hx0, hxn, hdx⟩ := hx
  obtain ⟨hy0, hyn, hdy⟩ := hy
  unfold impG
  by_cases hA : 0 < x ∧ x < y ∧ y < n
  · rw [if_pos hA]
    obtain ⟨_, hxy, _⟩ := hA
    by_cases h2 : x + y < n
    · rw [if_pos h2]; exact ⟨hx0, hxn, hdx⟩
    · rw [if_neg h2]
      by_cases h3 : x + y = n
      · rw [if_pos h3]
        by_cases h4 : x % 2 = y % 2 ∧ x.Prime ∧ y.Prime
        · exfalso
          obtain ⟨hpar, hpx, hpy⟩ := h4
          have hx2 := hpx.two_le
          rcases hpx.eq_one_or_self_of_dvd d hdx with hd1 | hd1
          · -- d = 1: then n = m is odd, but x + y is even
            subst hd1
            obtain ⟨j, hj⟩ := hm
            rw [one_mul] at hn
            omega
          · -- d = x is prime; then also d = y, contradicting x < y
            rcases hpy.eq_one_or_self_of_dvd d hdy with hd2 | hd2 <;> omega
        · rw [if_neg h4]; exact ⟨hx0, hxn, hdx⟩
      · rw [if_neg h3]; exact ⟨hy0, hyn, hdy⟩
  · rw [if_neg hA]
    by_cases hB : 0 < x ∧ x = y ∧ y < n ∧ x + y ≠ n
    · rw [if_pos hB]; exact ⟨hy0, hyn, hdy⟩
    · rw [if_neg hB]
      by_cases h6 : x ≤ y
      · exfalso
        rcases Nat.lt_or_ge x y with hlt | hge
        · exact hA ⟨hx0, hlt, hyn⟩
        · exact hB ⟨hx0, by omega, hyn, by omega⟩
      · rw [if_neg h6]
        exact ⟨by omega, by omega, dvd_add (Nat.dvd_sub hdn hdx) hdy⟩

/-- Every formula maps valuations into S back into S. -/
theorem eval_mem (φ : Fm) {ρ : ℕ → ℕ} (hρ : ∀ i, InS n d (ρ i)) :
    InS n d (φ.eval n ρ) := by
  induction φ with
  | var i => exact hρ i
  | neg a ih => exact neg_mem hn hm hd ih
  | imp a b iha ihb => exact imp_mem hn hm hd iha ihb

/-- **No tautologies** when n has an odd factor m ≥ 3 (cofactor d ≥ 1). -/
theorem no_tautology (hm3 : 3 ≤ m) (φ : Fm) : ¬ Tautology n φ := by
  intro hT
  have hdS : InS n d d := ⟨by omega, by rw [hn]; nlinarith, dvd_refl d⟩
  have hmem := eval_mem hn hm hd φ (ρ := fun _ => d) (fun _ => hdS)
  have heq := hT (fun _ => d) (fun _ => le_of_lt hdS.2.1)
  exact absurd heq (ne_of_lt hmem.2.1)

end

/-- The same statement in terms of n alone: if n > 0 has an odd divisor m ≥ 3
(equivalently, n is not a power of 2), the Goldbach matrix has no tautology —
whatever the truth of Goldbach's conjecture. -/
theorem no_tautology_of_odd_dvd {n m : ℕ} (hn0 : 0 < n) (hm : Odd m) (hm3 : 3 ≤ m)
    (hmn : m ∣ n) (φ : Fm) : ¬ Tautology n φ := by
  obtain ⟨d, hd⟩ := hmn
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; omega
    · exact h
  exact no_tautology (d := d) (m := m) (by rw [hd, mul_comm]) hm hd1 hm3 φ

/-! ## Powers of two: an explicit tautology (the liar does the work)

g(x) = ~x → x doubles every 0 < x < n/2, reflects n/2 < x < n to n − x (or jumps to n at a
prime pair), sends the liar n/2 to n, and fixes 0 and n.  For n = 2ᵏ the 2-adic valuation
grows every two steps until the liar is hit; afterwards y → y finishes the job.
No property of primes is used. -/

/-- one step g(x) = ~x → x, on values -/
def gv (n v : ℕ) : ℕ := impG n (n - v) v

lemma gv_zero {n : ℕ} (hn : 0 < n) : gv n 0 = 0 := by
  unfold gv impG; split_ifs <;> omega

lemma gv_n (n : ℕ) : gv n n = n := by
  unfold gv impG; split_ifs <;> omega

lemma gv_half {n v : ℕ} (hv : 0 < v) (h : 2 * v = n) : gv n v = n := by
  unfold gv impG; split_ifs <;> omega

lemma gv_small {n v : ℕ} (hv : 0 < v) (h : 2 * v < n) : gv n v = 2 * v := by
  unfold gv impG; split_ifs <;> omega

lemma gv_big {n v : ℕ} (hv : v < n) (h : n < 2 * v) : gv n v = n - v ∨ gv n v = n := by
  unfold gv impG; split_ifs <;> omega

/-- the invariant after 2j steps -/
def Q (n j y : ℕ) : Prop := y = n ∨ (2 ^ j ∣ y ∧ 0 < y ∧ y < n)

/-- in one more double step the invariant moves from level j to level j+1 -/
lemma Q_step {n k j y : ℕ} (hn : n = 2 ^ k) (hjk : j < k) (hy : Q n j y) :
    Q n (j + 1) (gv n (gv n y)) := by
  have hdn : 2 ^ (j + 1) ∣ n := hn ▸ pow_dvd_pow 2 hjk
  have hdn' : 2 ^ j ∣ n := hn ▸ pow_dvd_pow 2 hjk.le
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  -- level j+1 is preserved by a single step
  have keep : ∀ z, 2 ^ (j + 1) ∣ z → 0 < z → z < n → Q n (j + 1) (gv n z) := by
    intro z hz hz0 hzn
    rcases lt_trichotomy (2 * z) n with h | h | h
    · rw [gv_small hz0 h]
      exact Or.inr ⟨dvd_mul_of_dvd_right hz 2, by omega, h⟩
    · exact Or.inl (gv_half hz0 h)
    · rcases gv_big hzn h with h' | h'
      · rw [h']; exact Or.inr ⟨Nat.dvd_sub hdn hz, by omega, by omega⟩
      · exact Or.inl h'
  rcases hy with rfl | ⟨hd, hy0, hyn⟩
  · rw [gv_n, gv_n]; exact Or.inl rfl
  · rcases lt_trichotomy (2 * y) n with h | h | h
    · rw [gv_small hy0 h]
      exact keep _ (by rw [hpow]; exact mul_dvd_mul_left 2 hd) (by omega) h
    · rw [gv_half hy0 h, gv_n]; exact Or.inl rfl
    · rcases gv_big hyn h with h' | h'
      · rw [h']
        have hw : 2 ^ j ∣ n - y := Nat.dvd_sub hdn' hd
        rw [gv_small (by omega) (by omega)]
        exact Or.inr ⟨by rw [hpow]; exact mul_dvd_mul_left 2 hw, by omega, by omega⟩
      · rw [h', gv_n]; exact Or.inl rfl

lemma Q_iter {n k x : ℕ} (hn : n = 2 ^ k) (hx0 : 0 < x) (hxn : x ≤ n) :
    ∀ j, j ≤ k → Q n j ((gv n)^[2 * j] x) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.mul_zero, Function.iterate_zero, id_eq, pow_zero]
    rcases Nat.lt_or_ge x n with h | h
    · exact Or.inr ⟨one_dvd x, hx0, h⟩
    · exact Or.inl (by omega)
  | succ j ih =>
    intro hj
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact Q_step hn (by omega) (ih (by omega))

/-- after 2k steps every value is 0 or n -/
lemma gv_iter_final {n k x : ℕ} (hn : n = 2 ^ k) (hxn : x ≤ n) :
    (gv n)^[2 * k] x = 0 ∨ (gv n)^[2 * k] x = n := by
  have hn0 : 0 < n := by rw [hn]; exact Nat.pow_pos (by norm_num)
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · left
    induction 2 * k with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, gv_zero hn0]
  · right
    rcases Q_iter hn hx0 hxn k le_rfl with h | ⟨hd, h0, hlt⟩
    · exact h
    · exfalso
      have := Nat.le_of_dvd h0 hd
      omega

/-- the formula gᵐ(x), m steps -/
def gF : ℕ → Fm
  | 0 => .var 0
  | j + 1 => .imp (.neg (gF j)) (gF j)

lemma eval_gF (n : ℕ) (ρ : ℕ → ℕ) : ∀ j, (gF j).eval n ρ = (gv n)^[j] (ρ 0)
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', ← eval_gF n ρ j]
    rfl

/-- **For n = 2ᵏ the formula g²ᵏ(x) → g²ᵏ(x) is a tautology** (g(x) = ~x → x). -/
theorem tautology_pow_two (k : ℕ) (hk : 1 ≤ k) :
    Tautology (2 ^ k) (.imp (gF (2 * k)) (gF (2 * k))) := by
  intro ρ hρ
  show impG (2 ^ k) ((gF (2 * k)).eval (2 ^ k) ρ) ((gF (2 * k)).eval (2 ^ k) ρ) = 2 ^ k
  rw [eval_gF]
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  rcases gv_iter_final (n := 2 ^ k) (k := k) rfl (hρ 0) with h | h <;> rw [h] <;>
    unfold impG <;> split_ifs <;> omega

/-- **Complete answer to Karpenko's §VII.5 (natural reading).** For n ≥ 3 the Goldbach
matrix has a tautology iff n is a power of 2 — independently of Goldbach's conjecture. -/
theorem tautology_iff_pow_two (n : ℕ) (hn : 3 ≤ n) :
    (∃ φ, Tautology n φ) ↔ ∃ k, n = 2 ^ k := by
  constructor
  · rintro ⟨φ, hφ⟩
    by_contra hne
    push Not at hne
    -- n has an odd divisor ≥ 3
    obtain ⟨k, m, hm, hnm⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
    have hm3 : 3 ≤ m := by
      rcases hm with ⟨j, rfl⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact absurd (by simpa using hnm) (hne k)
      · omega
    exact no_tautology_of_odd_dvd (by omega) hm hm3 ⟨2 ^ k, by rw [hnm, mul_comm]⟩ φ hφ
  · rintro ⟨k, rfl⟩
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at hn
      · exact h
    exact ⟨_, tautology_pow_two k hk⟩

/-! ## Revision sequences of σ ≡ (~σ → σ) depend only on the odd part of n

`(gv n)^[j] x` is the revision sequence (in Hsiung's sense) of the self-referential sentence
σ ≡ ~σ → σ in the (n+1)-valued Goldbach matrix, started at the value x.
Write n = 2ᵛ·m, m odd.  After 2v transient steps every revision sequence is a scaled copy
(by 2ᵛ) of a revision sequence of the same sentence in the (m+1)-valued matrix.
Hence all revision periods are invariants of the odd part m alone. -/

lemma gv_zero' (n : ℕ) : gv n 0 = 0 := by
  unfold gv impG; split_ifs <;> omega

lemma gv_le {n v : ℕ} (hv : v ≤ n) : gv n v ≤ n := by
  unfold gv impG; split_ifs <;> omega

lemma gv_iter_le {n y : ℕ} (hy : y ≤ n) : ∀ j, (gv n)^[j] y ≤ n
  | 0 => hy
  | j + 1 => by rw [Function.iterate_succ_apply']; exact gv_le (gv_iter_le hy j)

/-- one step preserves divisibility by any divisor of n -/
lemma gv_dvd {n z e : ℕ} (hz : z ≤ n) (hen : e ∣ n) (hez : e ∣ z) : e ∣ gv n z := by
  rcases Nat.eq_zero_or_pos z with rfl | hz0
  · rw [gv_zero']; exact dvd_zero e
  rcases Nat.lt_or_ge z n with hzn | hzn
  · rcases lt_trichotomy (2 * z) n with h | h | h
    · rw [gv_small hz0 h]; exact Dvd.dvd.mul_left hez 2
    · rw [gv_half hz0 h]; exact hen
    · rcases gv_big hzn h with h' | h' <;> rw [h']
      · exact Nat.dvd_sub hen hez
      · exact hen
  · have : z = n := by omega
    subst this; rw [gv_n]; exact hen

/-- two steps raise the power of 2 dividing the value, as long as it still divides n -/
lemma dvd_step {n j y : ℕ} (hy : y ≤ n) (hn : 2 ^ (j + 1) ∣ n) (hd : 2 ^ j ∣ y) :
    2 ^ (j + 1) ∣ gv n (gv n y) ∧ gv n (gv n y) ≤ n := by
  have hn' : 2 ^ j ∣ n := (pow_dvd_pow 2 (Nat.le_succ j)).trans hn
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  refine ⟨?_, gv_le (gv_le hy)⟩
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · rw [gv_zero', gv_zero']; exact dvd_zero _
  rcases Nat.lt_or_ge y n with hyn | hyn
  · rcases lt_trichotomy (2 * y) n with h | h | h
    · rw [gv_small hy0 h]
      exact gv_dvd (by omega) hn (by rw [hpow]; exact mul_dvd_mul_left 2 hd)
    · rw [gv_half hy0 h, gv_n]; exact hn
    · rcases gv_big hyn h with h' | h'
      · rw [h', gv_small (by omega) (by omega), hpow]
        exact mul_dvd_mul_left 2 (Nat.dvd_sub hn' hd)
      · rw [h', gv_n]; exact hn
  · have : y = n := by omega
    subst this; rw [gv_n, gv_n]; exact hn

lemma dvd_iter {n v x : ℕ} (hn : 2 ^ v ∣ n) (hx : x ≤ n) :
    ∀ j, j ≤ v → 2 ^ j ∣ (gv n)^[2 * j] x ∧ (gv n)^[2 * j] x ≤ n := by
  intro j
  induction j with
  | zero => intro _; simp [hx]
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact dvd_step h2 ((pow_dvd_pow 2 hj).trans hn) h1

lemma gv_big_exact {n v : ℕ} (hv : v < n) (h : n < 2 * v)
    (hnp : ¬ ((n - v) % 2 = v % 2 ∧ (n - v).Prime ∧ v.Prime)) : gv n v = n - v := by
  unfold gv impG; split_ifs <;> first | omega | exact (hnp ‹_›).elim

/-- **Scaling.** On multiples of d the dynamics in Ł_{dm+1} is d times the dynamics in
Ł_{m+1} (m odd).  Goldbach pairs never interfere. -/
theorem gv_scale {d m y : ℕ} (hd : 1 ≤ d) (hm : Odd m) (hy : y ≤ m) :
    gv (d * m) (d * y) = d * gv m y := by
  obtain ⟨t, ht⟩ := hm
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · simp [gv_zero']
  rcases Nat.lt_or_ge y m with hym | hym
  · rcases Nat.lt_or_ge (2 * y) m with h | h
    · have h' : 2 * (d * y) < d * m := by nlinarith
      rw [gv_small (by positivity) h', gv_small hy0 h]; ring
    · have h2 : m < 2 * y := by omega
      have h' : d * m < 2 * (d * y) := by nlinarith
      have hlt : d * y < d * m := by nlinarith
      have e : d * m - d * y = d * (m - y) := by
        obtain ⟨k, rfl⟩ : ∃ k, m = y + k := ⟨m - y, by omega⟩
        simp [mul_add]
      have hnp_m : ¬ ((m - y) % 2 = y % 2 ∧ (m - y).Prime ∧ y.Prime) := by
        rintro ⟨hpar, _, _⟩; omega
      have hnp_n : ¬ ((d * m - d * y) % 2 = (d * y) % 2 ∧ (d * m - d * y).Prime ∧
          (d * y).Prime) := by
        rintro ⟨hpar, hp1, hp2⟩
        rcases Nat.eq_or_lt_of_le hd with hd1 | hd2
        · subst hd1; omega
        · rcases hp2.eq_one_or_self_of_dvd d (dvd_mul_right d y) with h1 | h1
          · omega
          · rcases hp1.eq_one_or_self_of_dvd d
                (Nat.dvd_sub (dvd_mul_right d m) (dvd_mul_right d y)) with h3 | h3
            · omega
            · rw [e] at h3
              have hy1 : y = 1 := by
                have : d * 1 = d * y := by rw [mul_one]; exact h1
                exact (Nat.eq_of_mul_eq_mul_left (by omega) this).symm
              have hmy : m - y = 1 := by
                have : d * 1 = d * (m - y) := by rw [mul_one]; exact h3
                exact (Nat.eq_of_mul_eq_mul_left (by omega) this).symm
              omega
      rw [gv_big_exact hlt h' hnp_n, gv_big_exact hym h2 hnp_m, e]
  · have : y = m := by omega
    subst this; rw [gv_n, gv_n]

theorem gv_iter_scale {d m y : ℕ} (hd : 1 ≤ d) (hm : Odd m) (hy : y ≤ m) :
    ∀ j, (gv (d * m))^[j] (d * y) = d * (gv m)^[j] y := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      gv_scale hd hm (gv_iter_le hy j)]

/-- **Revision periods depend only on the odd part.**  For n = 2ᵛ·m (m odd) and any start
value x, after 2v steps the revision sequence of σ ≡ ~σ → σ in Ł_{n+1} is 2ᵛ times a
revision sequence of the same sentence in Ł_{m+1}. -/
theorem revision_reduces_to_odd_part {v m x : ℕ} (hm : Odd m) (hx : x ≤ 2 ^ v * m) :
    ∃ y, y ≤ m ∧ ∀ j,
      (gv (2 ^ v * m))^[j] ((gv (2 ^ v * m))^[2 * v] x) = 2 ^ v * (gv m)^[j] y := by
  obtain ⟨hdvd, hle⟩ := dvd_iter (n := 2 ^ v * m) (v := v) (dvd_mul_right _ _) hx v le_rfl
  obtain ⟨y, hy⟩ := hdvd
  have hym : y ≤ m := by
    rw [hy] at hle; exact Nat.le_of_mul_le_mul_left hle (by positivity)
  refine ⟨y, hym, fun j => ?_⟩
  rw [hy]
  exact gv_iter_scale Nat.one_le_two_pow hm hym j

end Karpenko
