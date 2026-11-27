import LPT.Karpenko

/-!
# Exact revision periods of σ ≡ (~σ → σ) in the odd-valued Goldbach matrix

m odd.  "Small" values: 1 ≤ a, 2a < m.  From a small value, g = gv m reaches the next small
value rr m a (the representative of ±2a) after cc m a ∈ {1,2} steps.  We prove

  minimalPeriod (gv m) a = P + #{i < P : m < 4 · rrⁱ(a)},   P = minimalPeriod (rr m) a,

and that every small value is periodic (rr is injective on small values).  Since the
iterates rrⁱ(a), i < P, enumerate the ×2-orbit O of a in (ℤ/m∖{0})/±1 once, this is the
formula |O| + #{b ∈ O : b > m/4}.
-/

namespace Karpenko
open Function

/-- representative of ±2a among the small values -/
def rr (m a : ℕ) : ℕ := if 4 * a < m then 2 * a else m - 2 * a
/-- number of g-steps from a small value to the next small value -/
def cc (m a : ℕ) : ℕ := if 4 * a < m then 1 else 2
def Small (m a : ℕ) : Prop := 1 ≤ a ∧ 2 * a < m

lemma rr_lt {m a : ℕ} (h : 4 * a < m) : rr m a = 2 * a := by unfold rr; simp [h]
lemma rr_ge {m a : ℕ} (h : ¬ 4 * a < m) : rr m a = m - 2 * a := by unfold rr; simp [h]
lemma cc_lt {m a : ℕ} (h : 4 * a < m) : cc m a = 1 := by unfold cc; simp [h]
lemma cc_ge {m a : ℕ} (h : ¬ 4 * a < m) : cc m a = 2 := by unfold cc; simp [h]

section
variable {m : ℕ} (hm : Odd m)
include hm

lemma rr_small {a : ℕ} (ha : Small m a) : Small m (rr m a) := by
  obtain ⟨t, ht⟩ := hm; unfold rr Small at *; split_ifs <;> omega

lemma iterSmall {a : ℕ} (ha : Small m a) : ∀ i, Small m ((rr m)^[i] a)
  | 0 => ha
  | i + 1 => by rw [iterate_succ_apply']; exact rr_small hm (iterSmall ha i)

lemma rr_inj {a b : ℕ} (ha : Small m a) (hb : Small m b) (h : rr m a = rr m b) : a = b := by
  obtain ⟨t, ht⟩ := hm; unfold rr Small at *; split_ifs at h <;> omega

lemma rr_iter_inj : ∀ i {x y : ℕ}, Small m x → Small m y →
    (rr m)^[i] x = (rr m)^[i] y → x = y
  | 0, _, _, _, _, h => h
  | i + 1, _, _, hx, hy, h => by
    rw [iterate_succ_apply, iterate_succ_apply] at h
    exact rr_inj hm hx hy (rr_iter_inj i (rr_small hm hx) (rr_small hm hy) h)

/-- every small value is periodic for rr (pigeonhole + injectivity) -/
theorem small_periodic {a : ℕ} (ha : Small m a) : a ∈ periodicPts (rr m) := by
  obtain ⟨i, -, j, -, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (m / 2 + 1)) (t := Finset.Icc 1 (m / 2))
    (f := fun i => (rr m)^[i] a) (by simp)
    (by
      intro i _
      have := iterSmall hm ha i
      simp only [Small] at this
      show (rr m)^[i] a ∈ Finset.Icc 1 (m / 2)
      rw [Finset.mem_Icc]
      omega)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine ⟨j - i, by omega, ?_⟩
    show (rr m)^[j - i] a = a
    apply rr_iter_inj hm i (iterSmall hm ha (j - i)) ha
    rw [← iterate_add_apply, show i + (j - i) = j by omega]
    exact heq.symm
  · refine ⟨i - j, by omega, ?_⟩
    show (rr m)^[i - j] a = a
    apply rr_iter_inj hm j (iterSmall hm ha (i - j)) ha
    rw [← iterate_add_apply, show j + (i - j) = i by omega]
    exact heq

/-- from a small value, cc steps of g lead to rr -/
lemma gv_iter_cc {a : ℕ} (ha : Small m a) : (gv m)^[cc m a] a = rr m a := by
  obtain ⟨h1, h2⟩ := ha
  by_cases h : 4 * a < m
  · rw [cc_lt h, rr_lt h, iterate_one]; exact gv_small (by omega) (by omega)
  · rw [cc_ge h, rr_ge h]
    show gv m (gv m a) = m - 2 * a
    rw [gv_small (v := a) (by omega) (by omega)]
    obtain ⟨t, ht⟩ := hm
    exact gv_big_exact (by omega) (by omega) (by rintro ⟨hpar, _, _⟩; omega)

/-- total number of g-steps for k rr-steps -/
def SS (m a k : ℕ) : ℕ := ∑ i ∈ Finset.range k, cc m ((rr m)^[i] a)

omit hm in
lemma SS_succ (a k : ℕ) : SS m a (k + 1) = cc m ((rr m)^[k] a) + SS m a k := by
  simp only [SS, Finset.sum_range_succ]; ring

omit hm in
lemma SS_zero (a : ℕ) : SS m a 0 = 0 := by simp [SS]

omit hm in
lemma SS_strictMono (a : ℕ) : StrictMono (SS m a) :=
  strictMono_nat_of_lt_succ (fun k => by rw [SS_succ]; unfold cc; split_ifs <;> omega)

lemma gv_iter_SS {a : ℕ} (ha : Small m a) : ∀ k, (gv m)^[SS m a k] a = (rr m)^[k] a
  | 0 => by rw [SS_zero]; rfl
  | k + 1 => by
    rw [SS_succ, iterate_add_apply, gv_iter_SS ha k, gv_iter_cc hm (iterSmall hm ha k),
      iterate_succ_apply']

/-- the g-orbit of a small value: either at a small value rrᵏ a, or one step past it -/
lemma orbit_desc {a : ℕ} (ha : Small m a) : ∀ N, ∃ k,
    (N = SS m a k ∧ (gv m)^[N] a = (rr m)^[k] a) ∨
    (N = SS m a k + 1 ∧ m < 4 * (rr m)^[k] a ∧ (gv m)^[N] a = 2 * (rr m)^[k] a)
  | 0 => ⟨0, Or.inl ⟨(SS_zero a).symm, rfl⟩⟩
  | N + 1 => by
    obtain ⟨k, hk⟩ := orbit_desc ha N
    have hb := iterSmall hm ha k
    obtain ⟨hb1, hb2⟩ := hb
    obtain ⟨t, ht⟩ := hm
    rcases hk with ⟨hN, hv⟩ | ⟨hN, h4, hv⟩
    · by_cases h4 : 4 * (rr m)^[k] a < m
      · refine ⟨k + 1, Or.inl ⟨?_, ?_⟩⟩
        · rw [SS_succ, hN, cc_lt h4]; ring
        · rw [iterate_succ_apply', hv, iterate_succ_apply', rr_lt h4,
            gv_small (by omega) (by omega)]
      · refine ⟨k, Or.inr ⟨by rw [hN], by omega, ?_⟩⟩
        rw [iterate_succ_apply', hv, gv_small (by omega) (by omega)]
    · have h4' : ¬ 4 * (rr m)^[k] a < m := by omega
      refine ⟨k + 1, Or.inl ⟨?_, ?_⟩⟩
      · rw [SS_succ, hN, cc_ge h4']; ring
      · rw [iterate_succ_apply', hv, iterate_succ_apply', rr_ge h4',
          gv_big_exact (by omega) (by omega) (by rintro ⟨hpar, _, _⟩; omega)]

/-- return times of g to a small value are exactly the SS-times of rr-returns -/
lemma return_iff {a : ℕ} (ha : Small m a) (N : ℕ) :
    (gv m)^[N] a = a ↔ ∃ k, N = SS m a k ∧ (rr m)^[k] a = a := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := orbit_desc hm ha N
    rcases hk with ⟨hN, hv⟩ | ⟨hN, h4, hv⟩
    · exact ⟨k, hN, hv ▸ h⟩
    · exfalso
      rw [h] at hv
      obtain ⟨_, ha2⟩ := ha
      omega
  · rintro ⟨k, rfl, h⟩
    rw [gv_iter_SS hm ha]; exact h

/-- **minimal revision period** of a small value -/
theorem minimalPeriod_gv {a : ℕ} (ha : Small m a) :
    minimalPeriod (gv m) a = SS m a (minimalPeriod (rr m) a) := by
  have hS := SS_strictMono (m := m) a
  have hP : 0 < minimalPeriod (rr m) a :=
    minimalPeriod_pos_of_mem_periodicPts (small_periodic hm ha)
  have hrp : (rr m)^[minimalPeriod (rr m) a] a = a := isPeriodicPt_minimalPeriod (rr m) a
  have hgp : IsPeriodicPt (gv m) (SS m a (minimalPeriod (rr m) a)) a := by
    show (gv m)^[_] a = a
    rw [gv_iter_SS hm ha]; exact hrp
  have hSpos : 0 < SS m a (minimalPeriod (rr m) a) := by
    have := hS hP; rwa [SS_zero] at this
  apply le_antisymm (hgp.minimalPeriod_le hSpos)
  have hQpos : 0 < minimalPeriod (gv m) a :=
    minimalPeriod_pos_of_mem_periodicPts ⟨_, hSpos, hgp⟩
  obtain ⟨k, hk, hrk⟩ :=
    (return_iff hm ha _).mp (isPeriodicPt_minimalPeriod (gv m) a)
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [SS_zero] at hk; omega
    · exact h
  have hPk : minimalPeriod (rr m) a ≤ k := IsPeriodicPt.minimalPeriod_le hk0 hrk
  rw [hk]; exact hS.monotone hPk

/-- **Period formula**: P + #{i < P : m < 4·rrⁱ(a)}, with P the rr-period of a. -/
theorem period_formula {a : ℕ} (ha : Small m a) :
    minimalPeriod (gv m) a = minimalPeriod (rr m) a +
      ((Finset.range (minimalPeriod (rr m) a)).filter
        (fun i => m < 4 * (rr m)^[i] a)).card := by
  rw [minimalPeriod_gv hm ha]
  generalize minimalPeriod (rr m) a = P
  induction P with
  | zero => simp [SS_zero]
  | succ P ih =>
    rw [Finset.card_filter] at ih ⊢
    rw [SS_succ, ih, Finset.sum_range_succ]
    obtain ⟨t, ht⟩ := hm
    by_cases h : 4 * (rr m)^[P] a < m
    · rw [cc_lt h, if_neg (by omega)]; omega
    · rw [cc_ge h, if_pos (by omega)]; omega

end

end Karpenko
