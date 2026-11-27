import LPT.GoldLuk

/-!
# Łukasiewicz chains are prime for possible-translations semantics

Carnielli–Coniglio–Gabbay–Gouveia–Sernadas, Def. 9.2.3: a PTS for a consequence relation ⊨ is a
family of factors with translations such that Γ ⊨ φ iff every factor entails the translations.
A grammatical translation into a matrix A is the same as interpreting ~ and → by term
operations of A, so a factor is just a finite matrix (α, ~', →', D).

`luk_no_small_pts`: Ł_{n+1} (n ≥ 1) has no PTS all of whose factors have at most n elements.
Proof by pigeonhole with EQ(x,y) (designated iff x = y) and PH = ⋁_{i<j≤n} EQ(x_i, x_j).
Hence every finite Łukasiewicz chain is "prime" for PTS-splitting, prime n or not: Finn's
divisor structure lives on the level of clones, not of consequence relations.
-/

namespace Barrier
open Karpenko

/-- a finite matrix (factor) -/
structure Mat where
  α : Type
  [fin : Fintype α]
  neg : α → α
  imp : α → α → α
  des : α → Prop

attribute [instance] Mat.fin

def Mat.eval (M : Mat) (v : ℕ → M.α) : Fm → M.α
  | .var i => v i
  | .neg a => M.neg (M.eval v a)
  | .imp a b => M.imp (M.eval v a) (M.eval v b)

lemma Mat.eval_ren (M : Mat) (v : ℕ → M.α) (σ : ℕ → ℕ) :
    ∀ φ, M.eval v (ren σ φ) = M.eval (v ∘ σ) φ
  | .var _ => rfl
  | .neg a => by simp only [ren, Mat.eval, Mat.eval_ren M v σ a]
  | .imp a b => by simp only [ren, Mat.eval, Mat.eval_ren M v σ a, Mat.eval_ren M v σ b]

def Mat.Ent (M : Mat) (Γ : Set Fm) (φ : Fm) : Prop :=
  ∀ v : ℕ → M.α, (∀ γ ∈ Γ, M.des (M.eval v γ)) → M.des (M.eval v φ)

/-- consequence in Ł_{n+1} -/
def EntL (n : ℕ) (Γ : Set Fm) (φ : Fm) : Prop :=
  ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) → (∀ γ ∈ Γ, evalL n ρ γ = n) → evalL n ρ φ = n

/-! ### EQ and PH inside Ł_{n+1} -/

/-- EQ(x₀, x₁) -/
def eqLF (n : ℕ) : Fm := mF (BT n (.imp (.var 0) (.var 1))) (BT n (.imp (.var 1) (.var 0)))

lemma eval_eqF {n : ℕ} (hn : 0 < n) {ρ : ℕ → ℕ} (hρ : ∀ i, ρ i ≤ n) :
    evalL n ρ (eqLF n) = if ρ 0 = ρ 1 then n else 0 := by
  have h0 := hρ 0; have h1 := hρ 1
  show n - impL n (evalL n ρ (BT n _)) (n - evalL n ρ (BT n _)) = _
  have e1 : (if evalL n ρ (.imp (.var 0) (.var 1)) = n then n else 0) =
      if ρ 0 ≤ ρ 1 then n else 0 := by
    show (if impL n (ρ 0) (ρ 1) = n then n else 0) = _; unfold impL; split_ifs <;> omega
  have e2 : (if evalL n ρ (.imp (.var 1) (.var 0)) = n then n else 0) =
      if ρ 1 ≤ ρ 0 then n else 0 := by
    show (if impL n (ρ 1) (ρ 0) = n then n else 0) = _; unfold impL; split_ifs <;> omega
  rw [eval_BT hρ, eval_BT hρ, e1, e2, and_ite hn]
  congr 1; apply propext; omega

/-- EQ(x_i, x_j) -/
def eqIJ (n i j : ℕ) : Fm := ren (fun m => if m = 0 then i else j) (eqLF n)

lemma evalL_ren (n : ℕ) (ρ σ : ℕ → ℕ) : ∀ φ, evalL n ρ (ren σ φ) = evalL n (ρ ∘ σ) φ
  | .var _ => rfl
  | .neg a => by simp only [ren, evalL, evalL_ren n ρ σ a]
  | .imp a b => by simp only [ren, evalL, evalL_ren n ρ σ a, evalL_ren n ρ σ b]

lemma eval_eqIJ {n i j : ℕ} (hn : 0 < n) {ρ : ℕ → ℕ} (hρ : ∀ m, ρ m ≤ n) :
    evalL n ρ (eqIJ n i j) = if ρ i = ρ j then n else 0 := by
  unfold eqIJ; rw [evalL_ren, eval_eqF hn (fun m => by simp only [Function.comp]; split_ifs <;> exact hρ _)]
  simp

def botL (n : ℕ) : Fm := mF (boolL n) (.neg (boolL n))

lemma eval_botL {n : ℕ} {ρ : ℕ → ℕ} (hρ : ∀ i, ρ i ≤ n) : evalL n ρ (botL n) = 0 := by
  show n - impL n (evalL n ρ (boolL n)) (n - (n - evalL n ρ (boolL n))) = 0
  rw [eval_boolL (hρ 0)]; unfold impL; split_ifs <;> omega

/-- the pigeonhole formula over variables 0..k-1, indexed by t ↦ (t / k, t % k) -/
def phTerm (n k t : ℕ) : Fm := if t / k < t % k then eqIJ n (t / k) (t % k) else botL n
def phF (n k : ℕ) : ℕ → Fm
  | 0 => phTerm n k 0
  | t + 1 => orF (phF n k t) (phTerm n k (t + 1))

lemma eval_phF {n k : ℕ} (hn : 0 < n) {ρ : ℕ → ℕ} (hρ : ∀ m, ρ m ≤ n) : ∀ T,
    evalL n ρ (phF n k T) =
      if ∃ t ≤ T, t / k < t % k ∧ ρ (t / k) = ρ (t % k) then n else 0 := by
  have H1 : ∀ z, z ≤ n → impL n n z = z := fun _ hz => impL_h1 hz
  have H2 : ∀ y, impL n 0 y = n := impL_h2
  have H3 : ∀ u, u ≤ n → impL n u 0 = n - u := fun _ hu => impL_h3 hu
  have hterm : ∀ t, evalL n ρ (phTerm n k t) =
      if t / k < t % k ∧ ρ (t / k) = ρ (t % k) then n else 0 := by
    intro t; unfold phTerm
    split_ifs with h1 h2 h2
    · rw [eval_eqIJ hn hρ, if_pos h2.2]
    · rw [eval_eqIJ hn hρ, if_neg (fun h => h2 ⟨h1, h⟩)]
    · exact absurd h2.1 h1
    · exact eval_botL hρ
  intro T
  induction T with
  | zero =>
    show evalL n ρ (phTerm n k 0) = _
    rw [hterm 0]; congr 1; apply propext
    exact ⟨fun h => ⟨0, le_rfl, h⟩, fun ⟨t, ht, h⟩ => by rwa [show t = 0 by omega] at h⟩
  | succ T ih =>
    show n - (n - impL n (n - evalL n ρ (phF n k T)) (n - (n - evalL n ρ (phTerm n k (T + 1))))) = _
    rw [ih, hterm (T + 1), op_or H1 H2 H3 hn]
    congr 1; apply propext
    constructor
    · rintro (⟨t, ht, h⟩ | h)
      · exact ⟨t, by omega, h⟩
      · exact ⟨T + 1, le_rfl, h⟩
    · rintro ⟨t, ht, h⟩
      rcases Nat.lt_or_ge t (T + 1) with hlt | hge
      · exact Or.inl ⟨t, by omega, h⟩
      · right; rwa [show t = T + 1 by omega] at h

/-- index of the pair (i, j) -/
lemma pair_index {k i j : ℕ} (hi : i < k) (hj : j < k) :
    (i * k + j) / k = i ∧ (i * k + j) % k = j := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- **Ł_{n+1} has no possible-translations semantics with all factors of size ≤ n** -/
theorem luk_no_small_pts (n : ℕ) (hn : 0 < n) {I : Type} (A : I → Mat)
    (hsize : ∀ i, Fintype.card (A i).α ≤ n)
    (hpts : ∀ (Γ : Set Fm) (φ : Fm), EntL n Γ φ ↔ ∀ i, (A i).Ent Γ φ) : False := by
  set k := n + 1
  let PH := phF n k (k * k - 1)
  -- (1) EQ(x,x) is valid in Ł, hence in every factor
  have hrefl : ∀ i, (A i).Ent ∅ (eqIJ n 0 0) := by
    rw [← forall_congr' fun i => Iff.rfl]
    exact (hpts ∅ _).1 (fun ρ hρ _ => by rw [eval_eqIJ hn hρ, if_pos rfl])
  -- (2) EQ(x_a, x_b) ⊨ PH for a < b < k
  have hent : ∀ a b, a < b → b < k → ∀ i, (A i).Ent {eqIJ n a b} PH := by
    intro a b hab hb
    refine (hpts {eqIJ n a b} PH).1 (fun ρ hρ hΓ => ?_)
    have h := hΓ _ rfl
    rw [eval_eqIJ hn hρ] at h
    have hab' : ρ a = ρ b := by by_contra hc; rw [if_neg hc] at h; omega
    show evalL n ρ (phF n k (k * k - 1)) = n
    rw [eval_phF hn hρ, if_pos]
    obtain ⟨h1, h2⟩ := pair_index (k := k) (by omega : a < k) hb
    refine ⟨a * k + b, ?_, by rw [h1, h2]; exact hab, by rw [h1, h2]; exact hab'⟩
    have : a * k + b < k * k := by nlinarith
    omega
  -- (3) PH is valid in every factor (pigeonhole)
  have hvalid : ∀ i, (A i).Ent ∅ PH := by
    intro i v _
    have hcard : Fintype.card (A i).α < Fintype.card (Fin k) := by
      rw [Fintype.card_fin]; have := hsize i; omega
    obtain ⟨a, b, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin k => v t) hcard
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · apply hent a b h b.isLt i v
      intro γ hγ; rw [Set.mem_singleton_iff] at hγ; subst hγ
      have := hrefl i (fun _ => v a) (fun _ h => h.elim)
      unfold eqIJ at this ⊢
      rw [Mat.eval_ren] at this ⊢
      convert this using 2
      funext m; simp only [Function.comp]; split_ifs <;> simp [heq]
    · apply hent b a h a.isLt i v
      intro γ hγ; rw [Set.mem_singleton_iff] at hγ; subst hγ
      have := hrefl i (fun _ => v a) (fun _ h => h.elim)
      unfold eqIJ at this ⊢
      rw [Mat.eval_ren] at this ⊢
      convert this using 2
      funext m; simp only [Function.comp]; split_ifs <;> simp [heq]
  -- (4) but PH is not valid in Ł_{n+1}: take k distinct values
  have := (hpts ∅ PH).2 hvalid (fun m => min m n) (fun m => min_le_right _ _) (fun _ h => h.elim)
  rw [eval_phF hn (fun m => min_le_right _ _)] at this
  split_ifs at this with h
  · obtain ⟨t, -, hlt, heq⟩ := h
    have h1 : t / k < k := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · omega
      · exact lt_of_lt_of_le hlt (Nat.mod_lt _ hk).le
    have h2 : t % k < k := Nat.mod_lt _ (by omega)
    rw [min_eq_left (by omega), min_eq_left (by omega)] at heq
    omega
  · omega

end Barrier
