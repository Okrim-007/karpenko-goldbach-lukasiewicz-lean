import LPT.Reduce

/-!
# Separation of points in M_{2^k}(∅) — towards quasiprimality for all powers of two

P = ∅ (`PE`): no pair is designated.  g(u) = ~u → u, U(u) = u → ~u.

* values of g and U on the lower / upper half;
* `evalE_scale`: the even part of M_{2m}(∅) is a scaled copy of M_m(∅);
* `reach`: for n = 2ᵏ every u > 0 reaches n under g within 2k steps.
-/

namespace Barrier
open Karpenko

/-- g and U for the empty predicate -/
def gE (n u : ℕ) : ℕ := impP PE n (n - u) u
def UE (n u : ℕ) : ℕ := impP PE n u (n - u)

section values
variable {n u : ℕ}

lemma gE_zero (hn : 0 < n) : gE n 0 = 0 := by unfold gE impP PE; split_ifs <;> omega
lemma gE_n : gE n n = n := by unfold gE impP PE; split_ifs <;> omega
lemma gE_low (h0 : 0 < u) (h : 2 * u < n) : gE n u = 2 * u := by
  unfold gE impP PE; split_ifs <;> omega
lemma gE_half (h0 : 0 < u) (h : 2 * u = n) : gE n u = n := by
  unfold gE impP PE; split_ifs <;> omega
lemma gE_up (h : n < 2 * u) (hu : u < n) : gE n u = n - u := by
  unfold gE impP PE; split_ifs <;> simp_all <;> omega

lemma UE_low (h0 : 0 < u) (h : 2 * u < n) : UE n u = u := by
  unfold UE impP PE; split_ifs <;> first | omega | (exfalso; tauto)
lemma UE_up (h : n < 2 * u) (hu : u < n) : UE n u = 2 * (n - u) := by
  unfold UE impP PE; split_ifs <;> omega
lemma gE_le (hu : u ≤ n) : gE n u ≤ n := by unfold gE impP PE; split_ifs <;> omega
lemma UE_le (hu : u ≤ n) : UE n u ≤ n := by unfold UE impP PE; split_ifs <;> omega

end values

/-- scaling: the even elements of M_{2m}(∅) form a copy of M_m(∅) -/
lemma impE_scale {m x y : ℕ} (hx : x ≤ m) (hy : y ≤ m) :
    impP PE (2 * m) (2 * x) (2 * y) = 2 * impP PE m x y := by
  unfold impP PE; split_ifs <;> simp_all <;> omega

lemma evalE_scale {m a : ℕ} (ha : a ≤ m) :
    ∀ φ, evalP PE (2 * m) (fun _ => 2 * a) φ = 2 * evalP PE m (fun _ => a) φ
  | .var _ => rfl
  | .neg φ => by
    simp only [evalP, evalE_scale ha φ]
    have := evalP_le PE (n := m) (ρ := fun _ => a) (fun _ => ha) φ
    omega
  | .imp φ ψ => by
    simp only [evalP, evalE_scale ha φ, evalE_scale ha ψ]
    exact impE_scale (evalP_le PE (fun _ => ha) φ) (evalP_le PE (fun _ => ha) ψ)

/-! ### reaching n -/

def QE (n j y : ℕ) : Prop := y = n ∨ (2 ^ j ∣ y ∧ 0 < y ∧ y < n)

lemma QE_step {n k j y : ℕ} (hn : n = 2 ^ k) (hjk : j < k) (hy : QE n j y) :
    QE n (j + 1) (gE n (gE n y)) := by
  have hdn : 2 ^ (j + 1) ∣ n := hn ▸ pow_dvd_pow 2 hjk
  have hdn' : 2 ^ j ∣ n := hn ▸ pow_dvd_pow 2 hjk.le
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have keep : ∀ z, 2 ^ (j + 1) ∣ z → 0 < z → z < n → QE n (j + 1) (gE n z) := by
    intro z hz hz0 hzn
    rcases lt_trichotomy (2 * z) n with h | h | h
    · rw [gE_low hz0 h]; exact Or.inr ⟨dvd_mul_of_dvd_right hz 2, by omega, h⟩
    · exact Or.inl (gE_half hz0 h)
    · rw [gE_up h hzn]; exact Or.inr ⟨Nat.dvd_sub hdn hz, by omega, by omega⟩
  rcases hy with rfl | ⟨hd, hy0, hyn⟩
  · rw [gE_n, gE_n]; exact Or.inl rfl
  · rcases lt_trichotomy (2 * y) n with h | h | h
    · rw [gE_low hy0 h]
      exact keep _ (by rw [hpow]; exact mul_dvd_mul_left 2 hd) (by omega) h
    · rw [gE_half hy0 h, gE_n]; exact Or.inl rfl
    · rw [gE_up h hyn]
      have hw : 2 ^ j ∣ n - y := Nat.dvd_sub hdn' hd
      rw [gE_low (by omega) (by omega)]
      exact Or.inr ⟨by rw [hpow]; exact mul_dvd_mul_left 2 hw, by omega, by omega⟩

lemma QE_iter {n k x : ℕ} (hn : n = 2 ^ k) (hx0 : 0 < x) (hxn : x ≤ n) :
    ∀ j, j ≤ k → QE n j ((gE n)^[2 * j] x) := by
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
    exact QE_step hn (by omega) (ih (by omega))

/-- every u > 0 reaches n within 2k steps -/
theorem reach {n k x : ℕ} (hn : n = 2 ^ k) (hx0 : 0 < x) (hxn : x ≤ n) :
    (gE n)^[2 * k] x = n := by
  rcases QE_iter hn hx0 hxn k le_rfl with h | ⟨hd, h0, hlt⟩
  · exact h
  · exfalso; subst hn; have := Nat.le_of_dvd h0 hd; omega

lemma iter_n {n : ℕ} : ∀ j, (gE n)^[j] n = n
  | 0 => rfl
  | j + 1 => by rw [Function.iterate_succ_apply', iter_n j, gE_n]

lemma iter_zero {n : ℕ} (hn : 0 < n) : ∀ j, (gE n)^[j] 0 = 0
  | 0 => rfl
  | j + 1 => by rw [Function.iterate_succ_apply', iter_zero hn j, gE_zero hn]


/-! ### formulas -/

def gFm (φ : Fm) : Fm := .imp (.neg φ) φ
def UFm (φ : Fm) : Fm := .imp φ (.neg φ)

lemma eval_gFm (n : ℕ) (ρ : ℕ → ℕ) (φ : Fm) :
    evalP PE n ρ (gFm φ) = gE n (evalP PE n ρ φ) := rfl
lemma eval_UFm (n : ℕ) (ρ : ℕ → ℕ) (φ : Fm) :
    evalP PE n ρ (UFm φ) = UE n (evalP PE n ρ φ) := rfl

lemma eval_gAtE (n : ℕ) (ρ : ℕ → ℕ) (φ : Fm) :
    ∀ j, evalP PE n ρ (gAt φ j) = (gE n)^[j] (evalP PE n ρ φ)
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', ← eval_gAtE n ρ φ j]; rfl

/-! ### different halves -/

lemma iter_succ' {n : ℕ} (j u : ℕ) : (gE n)^[j + 1] u = (gE n)^[j] (gE n u) :=
  Function.iterate_succ_apply (gE n) j u

/-- a lower, b upper (both interior, not the liar): some g^j∘g or g^j∘U tells them apart -/
lemma diff_halves {n k a b : ℕ} (hn : n = 2 ^ k) (ha0 : 0 < a) (ha : 2 * a < n)
    (hb : n < 2 * b) (hbn : b < n) :
    ∃ j, ¬ ((gE n)^[j] (gE n a) = n ↔ (gE n)^[j] (gE n b) = n) ∨
      ¬ ((gE n)^[j] (UE n a) = n ↔ (gE n)^[j] (UE n b) = n) := by
  by_contra hcon
  simp only [not_exists, not_or, not_not] at hcon
  have hG : ∀ j, (gE n)^[j + 1] a = n ↔ (gE n)^[j] (n - b) = n := by
    intro j; rw [iter_succ', ← gE_up hb hbn]; exact (hcon j).1
  have hU : ∀ j, (gE n)^[j] a = n ↔ (gE n)^[j + 1] (n - b) = n := by
    intro j
    rw [iter_succ', gE_low (by omega) (by omega), ← UE_up hb hbn, ← UE_low ha0 ha]
    exact (hcon j).2
  -- hence H_a is invariant under shifting by 2
  have hshift : ∀ j, (gE n)^[j + 2] a = n → (gE n)^[j] a = n := by
    intro j h
    rw [hU j, ← hG (j + 1)]; exact h
  have hex : ∃ j, (gE n)^[j] a = n := ⟨2 * k, reach hn ha0 (by omega)⟩
  let T := Nat.find hex
  have hT : (gE n)^[T] a = n := Nat.find_spec hex
  have hT0 : T ≠ 0 := by intro h; rw [h] at hT; simp at hT; omega
  have hT1 : T ≠ 1 := by
    intro h; rw [h] at hT; simp only [Function.iterate_one] at hT
    rw [gE_low ha0 ha] at hT; omega
  have := Nat.find_min hex (show T - 2 < T by omega)
  apply this
  apply hshift
  rw [show T - 2 + 2 = T by omega]; exact hT

/-! ### separation by induction on k -/

/-- φ separates a and b in M_n(∅) -/
def Seps (n a b : ℕ) (φ : Fm) : Prop :=
  ¬ (evalP PE n (fun _ => a) φ = n ↔ evalP PE n (fun _ => b) φ = n)

lemma seps_comp {n a b : ℕ} {ψ φ : Fm}
    (h : Seps n (evalP PE n (fun _ => a) ψ) (evalP PE n (fun _ => b) ψ) φ) :
    Seps n a b (sub ψ φ) := by
  unfold Seps at *; rwa [evalP_sub, evalP_sub]

/-- scaled separation: from M_m to the even part of M_{2m} -/
lemma seps_scale {m a b : ℕ} {φ : Fm} (ha : a ≤ m) (hb : b ≤ m) (h : Seps m a b φ) :
    Seps (2 * m) (2 * a) (2 * b) φ := by
  unfold Seps at *
  rw [evalE_scale ha, evalE_scale hb]
  intro hiff; apply h
  constructor
  · intro e; have := hiff.mp (by omega); omega
  · intro e; have := hiff.mpr (by omega); omega

theorem separation : ∀ k a b, a ≤ 2 ^ k → b ≤ 2 ^ k → a ≠ b → ∃ φ, Seps (2 ^ k) a b φ := by
  intro k
  induction k with
  | zero =>
    intro a b ha hb hab
    refine ⟨.var 0, ?_⟩
    unfold Seps; simp only [evalP]; omega
  | succ k ih =>
    intro a b ha hb hab
    set n := 2 ^ (k + 1) with hn
    have hn2 : n = 2 * 2 ^ k := by rw [hn, pow_succ]; ring
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
    -- boundary points
    by_cases hbd : a = n ∨ b = n
    · refine ⟨.var 0, ?_⟩; unfold Seps; simp only [evalP]; omega
    by_cases hz : a = 0 ∨ b = 0
    · refine ⟨.neg (.var 0), ?_⟩; unfold Seps; simp only [evalP]; omega
    by_cases hl : 2 * a = n ∨ 2 * b = n
    · refine ⟨gFm (.var 0), ?_⟩
      unfold Seps; simp only [eval_gFm, evalP]
      have key : ∀ u, 0 < u → u < n → (gE n u = n ↔ 2 * u = n) := by
        intro u h0 hu
        rcases lt_trichotomy (2 * u) n with h | h | h
        · rw [gE_low h0 h]
        · rw [gE_half h0 h]; exact ⟨fun _ => h, fun _ => rfl⟩
        · rw [gE_up h hu]; omega
      rw [key a (by omega) (by omega), key b (by omega) (by omega)]; omega
    push_neg at hbd hz hl
    have ha' : a < n := lt_of_le_of_ne ha hbd.1
    have hb' : b < n := lt_of_le_of_ne hb hbd.2
    rcases Nat.lt_or_gt_of_ne hl.1 with hal | hau <;>
      rcases Nat.lt_or_gt_of_ne hl.2 with hbl | hbu
    · -- both lower: compose with g
      obtain ⟨ψ, hψ⟩ := ih a b (by omega) (by omega) hab
      refine ⟨sub (gFm (.var 0)) ψ, seps_comp ?_⟩
      simp only [eval_gFm, evalP]
      rw [gE_low (by omega) hal, gE_low (by omega) hbl, hn2]
      exact seps_scale (by omega) (by omega) hψ
    · -- a lower, b upper
      obtain ⟨j, hj | hj⟩ := diff_halves hn (by omega) hal hbu hb'
      · exact ⟨gAt (gFm (.var 0)) j, by unfold Seps; rwa [eval_gAtE, eval_gAtE]⟩
      · exact ⟨gAt (UFm (.var 0)) j, by unfold Seps; rwa [eval_gAtE, eval_gAtE]⟩
    · -- a upper, b lower
      obtain ⟨j, hj | hj⟩ := diff_halves hn (by omega) hbl hau ha'
      · exact ⟨gAt (gFm (.var 0)) j, by unfold Seps; rw [eval_gAtE, eval_gAtE]; tauto⟩
      · exact ⟨gAt (UFm (.var 0)) j, by unfold Seps; rw [eval_gAtE, eval_gAtE]; tauto⟩
    · -- both upper: compose with U
      obtain ⟨ψ, hψ⟩ := ih (n - a) (n - b) (by omega) (by omega) (by omega)
      refine ⟨sub (UFm (.var 0)) ψ, seps_comp ?_⟩
      simp only [eval_UFm, evalP]
      rw [UE_up hau ha', UE_up hbu hb']
      have h2 := seps_scale (m := 2 ^ k) (a := n - a) (b := n - b) (by omega) (by omega) hψ
      rw [← hn2] at h2; exact h2


/-! ### quasiprimality of M_{2^k}(∅) -/

/-- Booleanizer for ∅ -/
def boolE (k : ℕ) : Fm := .neg (gAt (.neg (.var 0)) (2 * k))

lemma eval_boolE {k : ℕ} {ρ : ℕ → ℕ} (hρ : ∀ i, ρ i ≤ 2 ^ k) :
    evalP PE (2 ^ k) ρ (boolE k) = if ρ 0 = 2 ^ k then 2 ^ k else 0 := by
  have hn : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
  show 2 ^ k - evalP PE (2 ^ k) ρ (gAt (.neg (.var 0)) (2 * k)) = _
  rw [eval_gAtE]
  show 2 ^ k - (gE (2 ^ k))^[2 * k] (2 ^ k - ρ 0) = _
  have := hρ 0
  by_cases h : ρ 0 = 2 ^ k
  · rw [if_pos h, h, Nat.sub_self, iter_zero hn, Nat.sub_zero]
  · rw [if_neg h, reach rfl (by omega) (by omega), Nat.sub_self]

/-- **Every M_{2^k}(∅) is quasiprimal**: the discriminator is a term operation. -/
theorem quasi_empty_pow_two (k : ℕ) : ∃ φ, IsDisc PE (2 ^ k) φ := by
  classical
  have hn : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
  -- one-sided separating formulas
  let f : ℕ → ℕ → Fm := fun a b =>
    if h : a ≤ 2 ^ k ∧ b ≤ 2 ^ k ∧ a ≠ b then
      (let φ := Classical.choose (separation k a b h.1 h.2.1 h.2.2)
       if evalP PE (2 ^ k) (fun _ => a) φ = 2 ^ k then φ else .neg (sub φ (boolE k)))
    else .var 0
  refine quasi_of_sep hn (boolE k) (fun ρ hρ => eval_boolE hρ) f ?_
  intro a b ha hb hab
  have hsep := Classical.choose_spec (separation k a b ha hb hab)
  set φ := Classical.choose (separation k a b ha hb hab)
  simp only [f, dif_pos (⟨ha, hb, hab⟩ : a ≤ 2 ^ k ∧ b ≤ 2 ^ k ∧ a ≠ b)]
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


/-! ### Finn-type statements -/

/-- **M_n(∅) is quasiprimal iff n is a power of two** (n ≥ 3) -/
theorem quasi_empty_iff (n : ℕ) (hn : 3 ≤ n) :
    (∃ φ, IsDisc PE n φ) ↔ ∃ k, n = 2 ^ k := by
  constructor
  · rintro ⟨φ, hφ⟩
    by_contra hk
    have hT : ¬ ∃ ψ, TautP PE n ψ := by
      rw [odd_pair_blind (P := PE) (fun _ _ h => h.elim) n hn]; exact hk
    exact not_quasi_of_no_taut (by omega) hT φ hφ
  · rintro ⟨k, rfl⟩; exact quasi_empty_pow_two k

lemma evalP_PG (n : ℕ) (ρ : ℕ → ℕ) : ∀ φ, evalP PG n ρ φ = φ.eval n ρ
  | .var _ => rfl
  | .neg φ => by simp only [evalP, Fm.eval, evalP_PG n ρ φ]
  | .imp φ ψ => by simp only [evalP, Fm.eval, evalP_PG n ρ φ, evalP_PG n ρ ψ]; rfl

/-- for the Goldbach matrix: quasiprimal ⇒ n is a power of two -/
theorem quasi_goldbach_pow_two (n : ℕ) (hn : 3 ≤ n) (h : ∃ φ, IsDisc PG n φ) :
    ∃ k, n = 2 ^ k := by
  obtain ⟨φ, hφ⟩ := h
  by_contra hk
  have hT : ¬ ∃ ψ, TautP PG n ψ := by
    rintro ⟨ψ, hψ⟩
    apply hk
    rw [← tautology_iff_pow_two n hn]
    exact ⟨ψ, fun ρ hρ => by rw [← evalP_PG]; exact hψ ρ hρ⟩
  exact not_quasi_of_no_taut (by omega) hT φ hφ

end Barrier
