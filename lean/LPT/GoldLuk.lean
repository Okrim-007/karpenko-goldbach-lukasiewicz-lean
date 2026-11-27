import LPT.Split

/-!
# M_n(G) translates into Ł_{n+1} for EVERY n

Generic machinery over `evalOp op` for any implication with
  op n z = z,  op 0 y = n,  op u 0 = n − u,  op x y ≤ n,
then separation of points inside Ł_{n+1} (by doubling b − a), characteristic terms, and
`goldbach_imp_luk_all`: the Goldbach implication is a term operation of Ł_{n+1} for every n ≥ 1.
-/

namespace Barrier
open Karpenko

section generic
variable {op : ℕ → ℕ → ℕ} {n : ℕ}
  (h1 : ∀ z, z ≤ n → op n z = z) (h2 : ∀ y, op 0 y = n) (h3 : ∀ u, u ≤ n → op u 0 = n - u)
  (h4 : ∀ x y, x ≤ n → y ≤ n → op x y ≤ n)

lemma evalOp_sub' (ρ : ℕ → ℕ) (ψ : Fm) :
    ∀ φ, evalOp op n ρ (sub ψ φ) = evalOp op n (fun _ => evalOp op n ρ ψ) φ
  | .var _ => rfl
  | .neg a => by simp only [sub, evalOp, evalOp_sub' ρ ψ a]
  | .imp a b => by simp only [sub, evalOp, evalOp_sub' ρ ψ a, evalOp_sub' ρ ψ b]

lemma evalOp_ren' (ρ σ : ℕ → ℕ) : ∀ φ, evalOp op n ρ (ren σ φ) = evalOp op n (ρ ∘ σ) φ
  | .var _ => rfl
  | .neg a => by simp only [ren, evalOp, evalOp_ren' ρ σ a]
  | .imp a b => by simp only [ren, evalOp, evalOp_ren' ρ σ a, evalOp_ren' ρ σ b]

include h1 h2 h3 in
lemma op_mbool {b c : ℕ} (hb : b = 0 ∨ b = n) (hc : c = 0 ∨ c = n) :
    n - op b (n - c) = if b = n ∧ c = n then n else 0 := by
  rcases hb with hb | hb <;> rcases hc with hc | hc <;> rw [hb, hc]
  · rw [h2]; simp
  · rw [h2]; simp
  · rw [Nat.sub_zero, h1 _ le_rfl, Nat.sub_self]; by_cases h : n = 0 <;> simp [h]
  · rw [Nat.sub_self, h3 _ le_rfl]; simp

lemma ite_isb (c : Prop) [Decidable c] : (if c then n else 0) = 0 ∨ (if c then n else 0) = n := by
  split_ifs <;> simp

include h1 h2 h3 in
lemma op_and (hn : 0 < n) (c d : Prop) [Decidable c] [Decidable d] :
    n - op (if c then n else 0) (n - if d then n else 0) = if c ∧ d then n else 0 := by
  rw [op_mbool h1 h2 h3 (ite_isb c) (ite_isb d)]
  by_cases hc : c <;> by_cases hd : d <;> simp [hc, hd] <;> omega

include h1 h2 h3 in
lemma op_or (hn : 0 < n) (c d : Prop) [Decidable c] [Decidable d] :
    n - (n - op (n - if c then n else 0) (n - (n - if d then n else 0))) =
      if c ∨ d then n else 0 := by
  have e1 : n - (if c then n else 0) = if ¬ c then n else 0 := by split_ifs <;> simp_all
  have e2 : n - (n - if d then n else 0) = if d then n else 0 := by split_ifs <;> simp
  have e3 : n - (if ¬ d then n else 0) = if d then n else 0 := by split_ifs <;> simp_all
  rw [e1, e2, ← e3, op_and h1 h2 h3 hn]
  by_cases hc : c <;> by_cases hd : d <;> simp [hc, hd]

instance : Nonempty Fm := ⟨.var 0⟩

include h1 h2 h3 h4 in
/-- generic: Booleanizer + two-sided separation ⇒ characteristic unary terms -/
theorem chars_op (hn : 0 < n) (B : Fm)
    (hB : ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) → evalOp op n ρ B = if ρ 0 = n then n else 0)
    (hsep : ∀ a b, a ≤ n → b ≤ n → a ≠ b → ∃ φ,
      ¬ (evalOp op n (fun _ => a) φ = n ↔ evalOp op n (fun _ => b) φ = n)) :
    ∃ χ : ℕ → Fm, ∀ a, a ≤ n → ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) →
      evalOp op n ρ (χ a) = if ρ 0 = a then n else 0 := by
  classical
  -- one-sided separators f a b with f(a) = n ≠ f(b)
  have hf : ∀ a b, a ≤ n → b ≤ n → a ≠ b → ∃ ψ : Fm,
      evalOp op n (fun _ => a) ψ = n ∧ evalOp op n (fun _ => b) ψ ≠ n := by
    intro a b ha hb hab
    obtain ⟨φ, hφ⟩ := hsep a b ha hb hab
    have hBv : ∀ c, c ≤ n → evalOp op n (fun _ => c) (.neg (sub φ B)) =
        if evalOp op n (fun _ => c) φ = n then 0 else n := by
      intro c hc
      show n - evalOp op n (fun _ => c) (sub φ B) = _
      rw [evalOp_sub', hB _ (fun _ => evalOp_le h4 (fun _ => hc) φ)]
      split_ifs <;> omega
    by_cases h : evalOp op n (fun _ => a) φ = n
    · exact ⟨φ, h, fun h' => hφ ⟨fun _ => h', fun _ => h⟩⟩
    · refine ⟨.neg (sub φ B), by rw [hBv a ha, if_neg h], ?_⟩
      have hb' : evalOp op n (fun _ => b) φ = n := by
        by_contra hb'; exact hφ ⟨fun h'' => absurd h'' h, fun h'' => absurd h'' hb'⟩
      rw [hBv b hb, if_pos hb']; omega
  choose! f hf using hf
  -- factor for b: B(f a b) (⊤ for b = a), χₐ = ⋀_{b ≤ n} factor b
  let top : Fm := orF B (.neg B)
  have htop : ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) → evalOp op n ρ top = n := by
    intro ρ hρ
    show n - (n - op (n - evalOp op n ρ B) (n - (n - (n - evalOp op n ρ B)))) = n
    rw [hB ρ hρ]
    by_cases h : ρ 0 = n
    · simp only [h, if_true, Nat.sub_self, Nat.sub_zero, h2]
    · simp only [h, if_false, Nat.sub_self, Nat.sub_zero, h1 n le_rfl]
  let fac : ℕ → ℕ → Fm := fun a b => if b = a then top else sub (sub (.var 0) (f a b)) B
  have hfac : ∀ a b ρ, (∀ i, ρ i ≤ n) → evalOp op n ρ (fac a b) =
      if b = a ∨ evalOp op n (fun _ => ρ 0) (f a b) = n then n else 0 := by
    intro a b ρ hρ
    by_cases hb : b = a
    · simp only [fac, if_pos hb, htop ρ hρ]; rw [if_pos (Or.inl hb)]
    · simp only [fac, if_neg hb]
      rw [evalOp_sub', hB _ (fun _ => evalOp_le h4 hρ _), evalOp_sub']
      show (if evalOp op n (fun _ => ρ 0) (f a b) = n then n else 0) = _
      by_cases hh : evalOp op n (fun _ => ρ 0) (f a b) = n <;> simp [hh, hb]
  let chi : ℕ → ℕ → Fm := fun a j => Nat.rec (fac a 0) (fun j acc => mF acc (fac a (j + 1))) j
  have hchi : ∀ a ρ, (∀ i, ρ i ≤ n) → ∀ j, evalOp op n ρ (chi a j) =
      if ∀ c ≤ j, c = a ∨ evalOp op n (fun _ => ρ 0) (f a c) = n then n else 0 := by
    intro a ρ hρ j
    induction j with
    | zero =>
      show evalOp op n ρ (fac a 0) = _
      rw [hfac a 0 ρ hρ]
      congr 1; apply propext
      exact ⟨fun h c hc => by rw [show c = 0 by omega]; exact h, fun h => h 0 le_rfl⟩
    | succ j ih =>
      show n - op (evalOp op n ρ (chi a j)) (n - evalOp op n ρ (fac a (j + 1))) = _
      rw [ih, hfac a (j + 1) ρ hρ, op_and h1 h2 h3 hn]
      congr 1; apply propext
      constructor
      · rintro ⟨hA, hB'⟩ c hc
        rcases Nat.lt_or_ge c (j + 1) with h | h
        · exact hA c (by omega)
        · rw [show c = j + 1 by omega]; exact hB'
      · intro h; exact ⟨fun c hc => h c (by omega), h (j + 1) le_rfl⟩
  refine ⟨fun a => chi a n, fun a ha ρ hρ => ?_⟩
  rw [hchi a ρ hρ n]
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

end generic

/-! ## separation inside Ł_{n+1} -/

lemma evalL_const_g {n u : ℕ} (hu : u ≤ n) :
    evalL n (fun _ => u) (gFm (.var 0)) = min n (2 * u) := by
  show impL n (n - u) u = _; unfold impL; omega

lemma evalL_const_s {n u : ℕ} (hu : u ≤ n) :
    evalL n (fun _ => u) (.neg (UFm (.var 0))) = 2 * u - n := by
  show n - impL n u (n - u) = _; unfold impL; omega

def SepsL (n a b : ℕ) (φ : Fm) : Prop :=
  ¬ (evalL n (fun _ => a) φ = n ↔ evalL n (fun _ => b) φ = n)

lemma sepsL_comp {n a b : ℕ} {ψ φ : Fm}
    (h : SepsL n (evalL n (fun _ => a) ψ) (evalL n (fun _ => b) ψ) φ) :
    SepsL n a b (sub ψ φ) := by
  unfold SepsL at *; rwa [evalL_sub, evalL_sub]

lemma sepL_aux (n : ℕ) : ∀ j a b, a < b → b ≤ n → n ≤ 2 ^ j * (b - a) →
    ∃ φ, SepsL n a b φ := by
  intro j
  induction j with
  | zero =>
    intro a b hab hb h
    refine ⟨.var 0, ?_⟩; unfold SepsL; simp only [evalL]; omega
  | succ j ih =>
    intro a b hab hb h
    have hp : 2 ^ (j + 1) * (b - a) = 2 ^ j * (2 * b - 2 * a) := by
      rw [pow_succ, Nat.mul_sub, Nat.mul_sub]; ring_nf
    rcases Nat.lt_or_ge (2 * b) n with hb2 | hb2
    · -- both lower: double
      obtain ⟨ψ, hψ⟩ := ih (2 * a) (2 * b) (by omega) (by omega) (by rw [← hp]; exact h)
      refine ⟨sub (gFm (.var 0)) ψ, sepsL_comp ?_⟩
      rw [evalL_const_g (by omega), evalL_const_g hb, min_eq_right (by omega),
        min_eq_right (by omega)]
      exact hψ
    · rcases Nat.lt_or_ge (2 * a) n with ha2 | ha2
      · -- split: g(b) = n, g(a) = 2a < n
        refine ⟨gFm (.var 0), ?_⟩
        unfold SepsL; rw [evalL_const_g (by omega), evalL_const_g hb]; omega
      · -- both upper: s(u) = 2u − n
        obtain ⟨ψ, hψ⟩ := ih (2 * a - n) (2 * b - n) (by omega) (by omega)
          (by have : 2 * b - n - (2 * a - n) = 2 * b - 2 * a := by omega
              rw [this, ← hp]; exact h)
        refine ⟨sub (.neg (UFm (.var 0))) ψ, sepsL_comp ?_⟩
        rw [evalL_const_s (by omega), evalL_const_s hb]
        exact hψ

theorem separationL {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hab : a ≠ b) :
    ∃ φ, SepsL n a b φ := by
  have hp : n < 2 ^ n := Nat.lt_two_pow_self
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact sepL_aux n n a b h hb (by nlinarith [Nat.sub_pos_of_lt h])
  · obtain ⟨φ, hφ⟩ := sepL_aux n n b a h ha (by nlinarith [Nat.sub_pos_of_lt h])
    exact ⟨φ, by unfold SepsL at *; tauto⟩

/-! ## the Goldbach implication inside Ł_{n+1} -/

lemma impL_h1 {n z : ℕ} (hz : z ≤ n) : impL n n z = z := by unfold impL; omega
lemma impL_h2 {n : ℕ} (y : ℕ) : impL n 0 y = n := by unfold impL; omega
lemma impL_h3 {n u : ℕ} (hu : u ≤ n) : impL n u 0 = n - u := by unfold impL; omega

/-- **the Goldbach implication is a term operation of Ł_{n+1}, for every n ≥ 1** -/
theorem goldbach_imp_luk_all (n : ℕ) (hn : 0 < n) : ∃ φ : Fm, ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) →
    evalL n ρ φ = impP PG n (ρ 0) (ρ 1) := by
  classical
  have H1 : ∀ z, z ≤ n → impL n n z = z := fun _ hz => impL_h1 hz
  have H2 : ∀ y, impL n 0 y = n := impL_h2
  have H3 : ∀ u, u ≤ n → impL n u 0 = n - u := fun _ hu => impL_h3 hu
  have H4 : ∀ x y, x ≤ n → y ≤ n → impL n x y ≤ n := impL_le'
  obtain ⟨χ, hχ⟩ := chars_op (op := impL n) H1 H2 H3 H4 hn (boolL n)
    (fun ρ hρ => by rw [← evalL_eq_op]; exact eval_boolL (hρ 0))
    (fun a b ha hb hab => by
      obtain ⟨φ, hφ⟩ := separationL ha hb hab
      exact ⟨φ, by rw [← evalL_eq_op, ← evalL_eq_op]; exact hφ⟩)
  obtain ⟨T, hT⟩ := empty_imp_luk_term n
  let bot : Fm := mF (boolL n) (.neg (boolL n))
  have hbot : ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) → evalOp (impL n) n ρ bot = 0 := by
    intro ρ hρ
    show n - impL n (evalOp (impL n) n ρ (boolL n)) (n - (n - evalOp (impL n) n ρ (boolL n))) = 0
    have hb : evalOp (impL n) n ρ (boolL n) = if ρ 0 = n then n else 0 := by
      show evalOp (impL n) n ρ (boolL n) = _
      rw [← evalL_eq_op]; exact eval_boolL (hρ 0)
    rw [hb]; split_ifs
    · rw [Nat.sub_self, Nat.sub_zero, impL_h1 le_rfl, Nat.sub_self]
    · rw [impL_h2, Nat.sub_self]
  let term : ℕ → Fm := fun a =>
    if Mark n a then mF (χ a) (ren (fun _ => 1) (χ (n - a))) else bot
  have hterm : ∀ a ρ, (∀ i, ρ i ≤ n) → evalOp (impL n) n ρ (term a) =
      if Mark n a ∧ ρ 0 = a ∧ ρ 1 = n - a then n else 0 := by
    intro a ρ hρ
    by_cases hm : Mark n a
    · simp only [term, if_pos hm]
      have ha : a ≤ n := by unfold Mark at hm; omega
      show n - impL n (evalOp (impL n) n ρ (χ a)) (n - evalOp (impL n) n ρ (ren (fun _ => 1) (χ (n - a)))) = _
      have e2 : evalOp (impL n) n ρ (ren (fun _ => 1) (χ (n - a))) = if ρ 1 = n - a then n else 0 := by
        show evalOp (impL n) n ρ _ = _
        rw [evalOp_ren', hχ (n - a) (by omega) (ρ ∘ fun _ => 1) (fun _ => hρ _)]; rfl
      rw [hχ a ha ρ hρ, e2, op_and H1 H2 H3 hn]
      by_cases h0 : ρ 0 = a <;> simp [h0, hm]
    · simp only [term, if_neg hm, hbot ρ hρ]; simp [hm]
  let cF : ℕ → Fm := fun j => Nat.rec (term 0) (fun j acc => orF acc (term (j + 1))) j
  have hc : ∀ ρ, (∀ i, ρ i ≤ n) → ∀ j, evalOp (impL n) n ρ (cF j) =
      if ∃ a ≤ j, Mark n a ∧ ρ 0 = a ∧ ρ 1 = n - a then n else 0 := by
    intro ρ hρ j
    induction j with
    | zero =>
      show evalOp (impL n) n ρ (term 0) = _
      rw [hterm 0 ρ hρ]; congr 1; apply propext
      exact ⟨fun h => ⟨0, le_rfl, h⟩, fun ⟨a, ha, h⟩ => by rwa [show a = 0 by omega] at h⟩
    | succ j ih =>
      show n - (n - impL n (n - evalOp (impL n) n ρ (cF j)) (n - (n - evalOp (impL n) n ρ (term (j + 1))))) = _
      rw [ih, hterm (j + 1) ρ hρ, op_or H1 H2 H3 hn]
      congr 1; apply propext
      constructor
      · rintro (⟨a, ha, h⟩ | h)
        · exact ⟨a, by omega, h⟩
        · exact ⟨j + 1, le_rfl, h⟩
      · rintro ⟨a, ha, h⟩
        rcases Nat.lt_or_ge a (j + 1) with hlt | hge
        · exact Or.inl ⟨a, by omega, h⟩
        · right; rwa [show a = j + 1 by omega] at h
  refine ⟨.imp (.neg (cF n)) T, fun ρ hρ => ?_⟩
  rw [evalL_eq_op]
  show impL n (n - evalOp (impL n) n ρ (cF n)) (evalOp (impL n) n ρ T) = _
  have hT' : evalOp (impL n) n ρ T = impP PE n (ρ 0) (ρ 1) := by
    show evalOp (impL n) n ρ T = _; rw [← evalL_eq_op]; exact hT ρ hρ
  rw [hc ρ hρ n, hT']
  have h0 := hρ 0; have h1 := hρ 1
  by_cases hm : ∃ a ≤ n, Mark n a ∧ ρ 0 = a ∧ ρ 1 = n - a
  · rw [if_pos hm, Nat.sub_self, impL_h2]
    obtain ⟨a, -, ⟨ha0, hlt, hpar, hP⟩, e0, e1⟩ := hm
    unfold impP
    rw [e0, e1, if_pos ⟨ha0, hlt, by omega⟩, if_neg (by omega), if_pos (by omega),
      if_pos ⟨hpar, hP⟩]
  · rw [if_neg hm, Nat.sub_zero, impL_h1 (impP_le PE h0 h1)]
    rcases impP_cases (P := PG) n (ρ 0) (ρ 1) with h | ⟨hx0, hxy, hyn, hsum, hpar, hP, -, -⟩
    · exact h.symm
    · exfalso; apply hm
      exact ⟨ρ 0, h0, ⟨hx0, by omega, by rw [show n - ρ 0 = ρ 1 by omega]; exact hpar,
        by rw [show n - ρ 0 = ρ 1 by omega]; exact hP⟩, rfl, by omega⟩

end Barrier
