import LPT.Equiv

/-!
# Separation in the Goldbach matrices M_{2^k}(G)

Key observation: the even part of M_{2m}(G) contains no designated pair (the only even prime is
2, and (2, 2) is not a pair x < y), so it is a scaled copy of M_m(∅) — the ∅-separation of
`Sep.lean` transfers.  Designated points are sent to n by g or by U in one step.
-/

namespace Barrier
open Karpenko

lemma prime_two_mul {x : ℕ} (h : (2 * x).Prime) : x = 1 := by
  rcases Nat.prime_mul_iff.mp h with ⟨_, h1⟩ | ⟨_, h2⟩
  · exact h1
  · omega

/-- the even part of M_{2m}(G) is M_m(∅) scaled -/
lemma impG_scale {m x y : ℕ} (hx : x ≤ m) (hy : y ≤ m) :
    impP PG (2 * m) (2 * x) (2 * y) = 2 * impP PE m x y := by
  by_cases hp : (2 * x).Prime ∧ (2 * y).Prime
  · have h1 := prime_two_mul hp.1; have h2 := prime_two_mul hp.2
    subst h1; subst h2
    unfold impP PE; split_ifs <;> omega
  · have hp' : ¬ PG (2 * x) (2 * y) := hp
    unfold impP PE
    simp only [hp', and_false, if_false]
    split_ifs <;> omega

lemma evalG_scale {m a : ℕ} (ha : a ≤ m) :
    ∀ φ, evalP PG (2 * m) (fun _ => 2 * a) φ = 2 * evalP PE m (fun _ => a) φ
  | .var _ => rfl
  | .neg φ => by
    simp only [evalP, evalG_scale ha φ]
    have := evalP_le PE (n := m) (ρ := fun _ => a) (fun _ => ha) φ
    omega
  | .imp φ ψ => by
    simp only [evalP, evalG_scale ha φ, evalG_scale ha ψ]
    exact impG_scale (evalP_le PE (fun _ => ha) φ) (evalP_le PE (fun _ => ha) ψ)

/-- g and U in the Goldbach matrix -/
lemma eval_gFm_G (n : ℕ) (ρ : ℕ → ℕ) (φ : Fm) :
    evalP PG n ρ (gFm φ) = gv n (evalP PG n ρ φ) := rfl

def UG (n u : ℕ) : ℕ := impP PG n u (n - u)

lemma eval_UFm_G (n : ℕ) (ρ : ℕ → ℕ) (φ : Fm) :
    evalP PG n ρ (UFm φ) = UG n (evalP PG n ρ φ) := rfl

lemma UG_low {n u : ℕ} (h0 : 0 < u) (h : 2 * u < n) : UG n u = u ∨ UG n u = n := by
  unfold UG impP; split_ifs <;> omega

lemma UG_up {n u : ℕ} (h : n < 2 * u) (hu : u < n) : UG n u = 2 * (n - u) := by
  unfold UG impP; split_ifs <;> omega

lemma UG_half {n u : ℕ} (h0 : 0 < u) (h : 2 * u = n) : UG n u = n := by
  unfold UG impP; split_ifs <;> omega

lemma eval_gAtG (n : ℕ) (ρ : ℕ → ℕ) (φ : Fm) :
    ∀ j, evalP PG n ρ (gAt φ j) = (gv n)^[j] (evalP PG n ρ φ)
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', ← eval_gAtG n ρ φ j]; rfl

lemma iter_gv_n {n : ℕ} : ∀ j, (gv n)^[j] n = n
  | 0 => rfl
  | j + 1 => by rw [Function.iterate_succ_apply', iter_gv_n j, gv_n]

/-- different halves, both unmarked -/
lemma diff_halvesG {n k a b : ℕ} (hn : n = 2 ^ k) (ha0 : 0 < a) (ha : 2 * a < n)
    (hUa : UG n a = a) (hb : n < 2 * b) (hbn : b < n) (hgb : gv n b = n - b) :
    ∃ j, ¬ ((gv n)^[j] (gv n a) = n ↔ (gv n)^[j] (gv n b) = n) ∨
      ¬ ((gv n)^[j] (UG n a) = n ↔ (gv n)^[j] (UG n b) = n) := by
  by_contra hcon
  simp only [not_exists, not_or, not_not] at hcon
  have hG : ∀ j, (gv n)^[j + 1] a = n ↔ (gv n)^[j] (n - b) = n := by
    intro j; rw [Function.iterate_succ_apply, ← hgb]; exact (hcon j).1
  have hU : ∀ j, (gv n)^[j] a = n ↔ (gv n)^[j + 1] (n - b) = n := by
    intro j
    rw [Function.iterate_succ_apply, gv_small (by omega) (by omega), ← UG_up hb hbn,
      ← hUa]
    exact (hcon j).2
  have hshift : ∀ j, (gv n)^[j + 2] a = n → (gv n)^[j] a = n := by
    intro j h; rw [hU j, ← hG (j + 1)]; exact h
  have hex : ∃ j, (gv n)^[j] a = n := ⟨2 * k, gv_iter_pos hn ha0 (by omega)⟩
  let T := Nat.find hex
  have hT : (gv n)^[T] a = n := Nat.find_spec hex
  have hT0 : T ≠ 0 := by intro h; rw [h] at hT; simp at hT; omega
  have hT1 : T ≠ 1 := by
    intro h; rw [h] at hT; simp only [Function.iterate_one] at hT
    rw [gv_small ha0 ha] at hT; omega
  exact Nat.find_min hex (show T - 2 < T by omega)
    (hshift _ (by rw [show T - 2 + 2 = T by omega]; exact hT))

/-- φ separates a and b in M_n(G) -/
def SepsG (n a b : ℕ) (φ : Fm) : Prop :=
  ¬ (evalP PG n (fun _ => a) φ = n ↔ evalP PG n (fun _ => b) φ = n)

lemma sepsG_comp {n a b : ℕ} {ψ φ : Fm}
    (h : SepsG n (evalP PG n (fun _ => a) ψ) (evalP PG n (fun _ => b) ψ) φ) :
    SepsG n a b (sub ψ φ) := by
  unfold SepsG at *; rwa [evalP_sub, evalP_sub]

lemma sepsG_scale {m a b : ℕ} {φ : Fm} (ha : a ≤ m) (hb : b ≤ m) (h : Seps m a b φ) :
    SepsG (2 * m) (2 * a) (2 * b) φ := by
  unfold Seps SepsG at *
  rw [evalG_scale ha, evalG_scale hb]
  intro hiff; apply h
  constructor
  · intro e; have := hiff.mp (by omega); omega
  · intro e; have := hiff.mpr (by omega); omega

/-- a one-step separator: f(a) = n ≠ f(b) -/
lemma sepsG_of {n a b : ℕ} {φ : Fm} (h1 : evalP PG n (fun _ => a) φ = n)
    (h2 : evalP PG n (fun _ => b) φ ≠ n) : SepsG n a b φ := by
  unfold SepsG; tauto

lemma sepsG_symm {n a b : ℕ} {φ : Fm} (h : SepsG n a b φ) : SepsG n b a φ := by
  unfold SepsG at *; tauto

/-- **separation in M_{2^k}(G)** -/
theorem separationG (k : ℕ) (a b : ℕ) (ha : a ≤ 2 ^ k) (hb : b ≤ 2 ^ k) (hab : a ≠ b) :
    ∃ φ, SepsG (2 ^ k) a b φ := by
  set n := 2 ^ k with hndef
  -- boundary points
  by_cases hbd : a = n ∨ b = n
  · exact ⟨.var 0, by unfold SepsG; simp only [evalP]; omega⟩
  by_cases hz : a = 0 ∨ b = 0
  · exact ⟨.neg (.var 0), by unfold SepsG; simp only [evalP]; omega⟩
  push_neg at hbd hz
  have ha' : a < n := lt_of_le_of_ne ha hbd.1
  have hb' : b < n := lt_of_le_of_ne hb hbd.2
  -- k ≥ 1 from now on
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exfalso; subst hk; simp [hndef] at ha'; omega
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hn2 : n = 2 * 2 ^ k' := by rw [hndef, pow_succ]; ring
  -- the liar
  have liar_case : ∀ u v, 0 < u → u < n → 0 < v → v < n → u ≠ v → 2 * u = n →
      ∃ φ, SepsG n u v φ := by
    intro u v hu0 hun hv0 hvn huv hl
    rcases lt_trichotomy (2 * v) n with h | h | h
    · refine ⟨gFm (.var 0), sepsG_of ?_ ?_⟩
      · simp only [eval_gFm_G, evalP]; exact gv_half hu0 hl
      · simp only [eval_gFm_G, evalP]; rw [gv_small hv0 h]; omega
    · omega
    · refine ⟨UFm (.var 0), sepsG_of ?_ ?_⟩
      · simp only [eval_UFm_G, evalP]; exact UG_half hu0 hl
      · simp only [eval_UFm_G, evalP]; rw [UG_up h hvn]; omega
  by_cases hl : 2 * a = n ∨ 2 * b = n
  · rcases hl with hl | hl
    · exact liar_case a b (by omega) ha' (by omega) hb' hab hl
    · exact (liar_case b a (by omega) hb' (by omega) ha' (Ne.symm hab) hl).imp
        fun _ h => sepsG_symm h
  push_neg at hl
  -- lower/upper halves
  have halves : ∀ u v, 0 < u → 2 * u < n → n < 2 * v → v < n → ∃ φ, SepsG n u v φ := by
    intro u v hu0 hu hv hvn
    rcases gv_big hvn hv with hgv | hgv
    · rcases UG_low hu0 hu with hUu | hUu
      · obtain ⟨j, hj | hj⟩ := diff_halvesG rfl hu0 hu hUu hv hvn hgv
        · exact ⟨gAt (gFm (.var 0)) j, by unfold SepsG; rwa [eval_gAtG, eval_gAtG]⟩
        · exact ⟨gAt (UFm (.var 0)) j, by unfold SepsG; rwa [eval_gAtG, eval_gAtG]⟩
      · -- u is a designated lower point: U(u) = n, U(v) = 2(n − v) ≠ n
        refine ⟨UFm (.var 0), sepsG_of ?_ ?_⟩
        · simp only [eval_UFm_G, evalP]; exact hUu
        · simp only [eval_UFm_G, evalP]; rw [UG_up hv hvn]; omega
    · -- v is a designated upper point: g(v) = n, g(u) = 2u ≠ n
      refine ⟨gFm (.var 0), sepsG_symm (sepsG_of ?_ ?_)⟩
      · simp only [eval_gFm_G, evalP]; exact hgv
      · simp only [eval_gFm_G, evalP]; rw [gv_small hu0 hu]; omega
  rcases Nat.lt_or_gt_of_ne hl.1 with hal | hau <;>
    rcases Nat.lt_or_gt_of_ne hl.2 with hbl | hbu
  · -- both lower: compose with g, use ∅-separation at level k'
    obtain ⟨ψ, hψ⟩ := separation k' a b (by omega) (by omega) hab
    refine ⟨sub (gFm (.var 0)) ψ, sepsG_comp ?_⟩
    simp only [eval_gFm_G, evalP]
    rw [gv_small (by omega) hal, gv_small (by omega) hbl, hn2]
    exact sepsG_scale (by omega) (by omega) hψ
  · exact halves a b (by omega) hal hbu hb'
  · exact (halves b a (by omega) hbl hau ha').imp fun _ h => sepsG_symm h
  · -- both upper: compose with U
    obtain ⟨ψ, hψ⟩ := separation k' (n - a) (n - b) (by omega) (by omega) (by omega)
    refine ⟨sub (UFm (.var 0)) ψ, sepsG_comp ?_⟩
    simp only [eval_UFm_G, evalP]
    rw [UG_up hau ha', UG_up hbu hb']
    have h2 := sepsG_scale (m := 2 ^ k') (a := n - a) (b := n - b) (by omega) (by omega) hψ
    rw [← hn2] at h2; exact h2


/-! ### generic: two-sided separation + Booleanizer ⇒ characteristic terms -/

section generic
variable {P : ℕ → ℕ → Prop} [DecidableRel P] {n : ℕ} (hn : 0 < n) (B : Fm)
  (hB : ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) → evalP P n ρ B = if ρ 0 = n then n else 0)
  (hsep : ∀ a b, a ≤ n → b ≤ n → a ≠ b → ∃ φ,
    ¬ (evalP P n (fun _ => a) φ = n ↔ evalP P n (fun _ => b) φ = n))
include hn hB hsep

lemma chars_generic : ∃ χ : ℕ → Fm, ∀ a, a ≤ n → ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) →
    evalP P n ρ (χ a) = if ρ 0 = a then n else 0 := by
  classical
  let f : ℕ → ℕ → Fm := fun a b =>
    if h : a ≤ n ∧ b ≤ n ∧ a ≠ b then
      (let φ := Classical.choose (hsep a b h.1 h.2.1 h.2.2)
       if evalP P n (fun _ => a) φ = n then φ else .neg (sub φ B))
    else .var 0
  have hf : ∀ a b, a ≤ n → b ≤ n → a ≠ b →
      evalP P n (fun _ => a) (f a b) = n ∧ evalP P n (fun _ => b) (f a b) ≠ n := by
    intro a b ha hb hab
    have hs := Classical.choose_spec (hsep a b ha hb hab)
    set φ := Classical.choose (hsep a b ha hb hab)
    simp only [f, dif_pos (⟨ha, hb, hab⟩ : a ≤ n ∧ b ≤ n ∧ a ≠ b)]
    have hBv : ∀ c, c ≤ n → evalP P n (fun _ => c) (.neg (sub φ B)) =
        if evalP P n (fun _ => c) φ = n then 0 else n := by
      intro c hc
      show n - evalP P n (fun _ => c) (sub φ B) = _
      rw [evalP_sub, hB _ (fun _ => evalP_le P (fun _ => hc) φ)]
      split_ifs <;> omega
    by_cases h : evalP P n (fun _ => a) φ = n
    · rw [if_pos h]; exact ⟨h, fun h' => hs ⟨fun _ => h', fun _ => h⟩⟩
    · rw [if_neg h, hBv a ha, hBv b hb, if_neg h]
      have hb' : evalP P n (fun _ => b) φ = n := by
        by_contra hb'; exact hs ⟨fun h'' => absurd h'' h, fun h'' => absurd h'' hb'⟩
      rw [if_pos hb']; exact ⟨rfl, by omega⟩
  exact ⟨fun a => chiF B f a n, fun a ha ρ hρ => chars_of_sep hn B hB f hf a ha hρ⟩

lemma quasi_generic : ∃ φ, IsDisc P n φ := by
  classical
  obtain ⟨χ, hχ⟩ := chars_generic hn B hB hsep
  let χ' : ℕ → Fm := fun a => if a ≤ n then χ a else mF B (.neg B)
  refine ⟨discF χ' n, disc_of_chars hn χ' ?_⟩
  intro a ρ hρ
  by_cases ha : a ≤ n
  · simp only [χ', if_pos ha]; exact hχ a ha ρ hρ
  · simp only [χ', if_neg ha]
    show n - impP P n (evalP P n ρ B) (n - (n - evalP P n ρ B)) = _
    rw [if_neg (show ¬ ρ 0 = a by have := hρ 0; omega), hB ρ hρ]
    split_ifs
    · rw [Nat.sub_self, Nat.sub_zero, imp_n_left_le le_rfl, Nat.sub_self]
    · simp only [Nat.sub_zero, Nat.sub_self, impP_zero_left]

end generic

/-- **M_{2^k}(G) is quasiprimal** -/
theorem quasi_goldbach_pow_two' (k : ℕ) : ∃ φ, IsDisc PG (2 ^ k) φ :=
  quasi_generic (Nat.pow_pos (by norm_num)) (boolF k) (fun ρ hρ => eval_boolF (hρ 0))
    (fun a b ha hb hab => separationG k a b ha hb hab)

/-- **Finn-type theorem for the Goldbach matrix**: M_n(G), n ≥ 3, is quasiprimal iff n is a
power of two — and this does not depend on Goldbach's conjecture. -/
theorem quasi_goldbach_iff (n : ℕ) (hn : 3 ≤ n) :
    (∃ φ, IsDisc PG n φ) ↔ ∃ k, n = 2 ^ k := by
  constructor
  · exact quasi_goldbach_pow_two n hn
  · rintro ⟨k, rfl⟩; exact quasi_goldbach_pow_two' k


/-! ### the reverse inclusion: →^∅ is a term operation of M_{2^k}(G) -/

lemma or_boolP {P : ℕ → ℕ → Prop} [DecidableRel P] {n b c : ℕ} (hn : 0 < n)
    (hb : IsBool n b) (hc : IsBool n c) :
    n - (n - impP P n (n - b) (n - (n - c))) = if b = n ∨ c = n then n else 0 := by
  have h1 : IsBool n (n - b) := by rcases hb with rfl | rfl <;> simp [IsBool]
  have h2 : IsBool n (n - c) := by rcases hc with rfl | rfl <;> simp [IsBool]
  rw [m_bool hn h1 h2]
  rcases hb with hb | hb <;> rcases hc with hc | hc <;> rw [hb, hc] <;> split_ifs <;> omega

/-- **→^∅ is a term operation of M_{2^k}(G)**; with `goldbach_imp_term` the two matrices are
term-equivalent: they have the same clone. -/
theorem empty_imp_term (k : ℕ) : ∃ φ : Fm, ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ 2 ^ k) →
    evalP PG (2 ^ k) ρ φ = impP PE (2 ^ k) (ρ 0) (ρ 1) := by
  classical
  set n := 2 ^ k with hndef
  have hn : 0 < n := Nat.pow_pos (by norm_num)
  obtain ⟨χ, hχ⟩ := chars_generic (P := PG) hn (boolF k) (fun ρ hρ => eval_boolF (hρ 0))
    (fun a b ha hb hab => separationG k a b ha hb hab)
  let bot : Fm := mF (boolF k) (.neg (boolF k))
  let term : ℕ → Fm := fun a =>
    if Mark n a then mF (χ a) (ren (fun _ => 1) (χ (n - a))) else bot
  let cF : ℕ → Fm := fun j => Nat.rec (term 0) (fun j acc => orF acc (term (j + 1))) j
  have hbot : ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) → evalP PG n ρ bot = 0 := by
    intro ρ hρ
    show n - impP PG n (evalP PG n ρ (boolF k)) (n - (n - evalP PG n ρ (boolF k))) = 0
    rw [eval_boolF (hρ 0)]
    split_ifs
    · rw [Nat.sub_self, Nat.sub_zero, imp_n_left_le le_rfl, Nat.sub_self]
    · rw [impP_zero_left, Nat.sub_self]
  have hterm : ∀ a ρ, (∀ i, ρ i ≤ n) → evalP PG n ρ (term a) =
      if Mark n a ∧ ρ 0 = a ∧ ρ 1 = n - a then n else 0 := by
    intro a ρ hρ
    by_cases hm : Mark n a
    · simp only [term, if_pos hm]
      have ha : a ≤ n := by unfold Mark at hm; omega
      have h1 := hχ a ha ρ hρ
      have h2 : evalP PG n ρ (ren (fun _ => 1) (χ (n - a))) = if ρ 1 = n - a then n else 0 := by
        rw [evalP_ren, hχ (n - a) (by omega) (ρ ∘ fun _ => 1) (fun _ => hρ _)]; rfl
      show n - impP PG n (evalP PG n ρ (χ a)) (n - evalP PG n ρ (ren (fun _ => 1) (χ (n - a)))) = _
      rw [h1, h2, m_bool hn (bool_ite _) (bool_ite _)]
      split_ifs <;> simp_all
    · simp only [term, if_neg hm, hbot ρ hρ]; simp [hm]
  have hc : ∀ j ρ, (∀ i, ρ i ≤ n) → evalP PG n ρ (cF j) =
      if ∃ a ≤ j, Mark n a ∧ ρ 0 = a ∧ ρ 1 = n - a then n else 0 := by
    intro j ρ hρ
    induction j with
    | zero =>
      show evalP PG n ρ (term 0) = _
      rw [hterm 0 ρ hρ]
      congr 1; apply propext
      constructor
      · intro h; exact ⟨0, le_rfl, h⟩
      · rintro ⟨a, ha, h⟩; rw [show a = 0 by omega] at h; exact h
    | succ j ih =>
      show n - (n - impP PG n (n - evalP PG n ρ (cF j))
        (n - (n - evalP PG n ρ (term (j + 1))))) = _
      rw [ih, hterm (j + 1) ρ hρ, or_boolP hn (bool_ite _) (bool_ite _)]
      congr 1; apply propext
      constructor
      · rintro (h | h)
        · by_contra hh; rw [if_neg (fun ⟨a, ha, h'⟩ => hh ⟨a, by omega, h'⟩)] at h; omega
        · by_contra hh; rw [if_neg (fun h' => hh ⟨j + 1, le_rfl, h'⟩)] at h; omega
      · rintro ⟨a, ha, h⟩
        rcases Nat.lt_or_ge a (j + 1) with hlt | hge
        · left; rw [if_pos ⟨a, by omega, h⟩]
        · right; rw [if_pos (by rw [show a = j + 1 by omega] at h; exact h)]
  -- select: m(~c → (x →G y), c → x)
  refine ⟨mF (.imp (.neg (cF n)) (.imp (.var 0) (.var 1))) (.imp (cF n) (.var 0)),
    fun ρ hρ => ?_⟩
  show n - impP PG n (impP PG n (n - evalP PG n ρ (cF n)) (impP PG n (ρ 0) (ρ 1)))
    (n - impP PG n (evalP PG n ρ (cF n)) (ρ 0)) = _
  rw [hc n ρ hρ]
  have h0 := hρ 0; have h1 := hρ 1
  have hw : impP PG n (ρ 0) (ρ 1) ≤ n := impP_le PG h0 h1
  by_cases hm : ∃ a ≤ n, Mark n a ∧ ρ 0 = a ∧ ρ 1 = n - a
  · rw [if_pos hm, Nat.sub_self, impP_zero_left, imp_n_left_le h0, m_left h0]
    obtain ⟨a, -, ⟨ha0, hlt, -, -⟩, e0, e1⟩ := hm
    unfold impP PE
    rw [e0, e1, if_pos ⟨ha0, hlt, by omega⟩, if_neg (by omega), if_pos (by omega)]
    simp
  · rw [if_neg hm, Nat.sub_zero, imp_n_left_le hw, impP_zero_left, m_right hw]
    rcases impP_cases (P := PG) n (ρ 0) (ρ 1) with h | ⟨hx0, hxy, hyn, hsum, hpar, hP, -, -⟩
    · exact h
    · exfalso; apply hm
      exact ⟨ρ 0, h0, ⟨hx0, by omega, by rw [show n - ρ 0 = ρ 1 by omega]; exact hpar,
        by rw [show n - ρ 0 = ρ 1 by omega]; exact hP⟩, rfl, by omega⟩

end Barrier
