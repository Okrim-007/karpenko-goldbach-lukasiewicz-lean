import Mathlib
import LPT.LiarSieve

/-!
# Modal paradoxes on divisibility frames (note 3, Hsiung JPL 2021)

Necessity is evaluated Kripke-style on a digraph (Hsiung, *Unwinding modal paradoxes on
digraphs*): `□A` holds at `u` iff `A` holds at every successor of `u`.  A *Boolean modal net*
with `k` sentences is a map `F : (Fin k → Bool) → (Fin k → Bool)` (`φᵢ ↔ fᵢ(□φ₀,…,□φ_{k-1})`).

* `cover_unique`, `cover_exists`: on the covering frame `n → n / q` (`q` prime, `q ∣ n`) the
  admissible assignment exists, is unique and equals `F^[Ω n + 1] ⊤`.
* `cover_liar`: for the modal liar `φ ↔ ¬□φ` the value at `n` is `λ(n) = -1`.
* `gl_pmorphism`: on the transitive frame `n → d` (`d ∣ n`, `d < n`; a GL-frame) every
  admissible assignment depends only on `Ω n` (`Ω` is a p-morphism onto `(ℕ, >)`).
* `gl_eventually_const`: … and it is eventually constant in `Ω n`.
* `gl_liar`: for the modal liar the value is `n ≠ 1` (the fixed point `¬□⊥`): parity is lost.
-/

namespace ModalDivisor
open ArithmeticFunction Classical

variable {k : ℕ} (F : (Fin k → Bool) → (Fin k → Bool))

/-- Admissibility on the covering divisor frame `n → n / q`. -/
def CoverAdm (v : ℕ → Fin k → Bool) : Prop :=
  ∀ n, 1 ≤ n → v n = F (fun i => decide (∀ q, q.Prime → q ∣ n → v (n / q) i = true))

/-- Admissibility on the transitive divisor frame `n → d`, `d ∣ n`, `d < n` (a GL-frame). -/
def GLAdm (v : ℕ → Fin k → Bool) : Prop :=
  ∀ n, 1 ≤ n → v n = F (fun i => decide (∀ d, d ∣ n → d < n → v d i = true))

lemma cardFactors_div_prime {n q : ℕ} (hn : 1 ≤ n) (hq : q.Prime) (hqn : q ∣ n) :
    cardFactors (n / q) + 1 = cardFactors n := by
  obtain ⟨m, rfl⟩ := hqn
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  rw [Nat.mul_div_cancel_left m hq.pos, cardFactors_mul hq.ne_zero hm,
    cardFactors_apply_prime hq]
  ring

lemma div_prime_pos {n q : ℕ} (hn : 1 ≤ n) (hq : q.Prime) (hqn : q ∣ n) : 1 ≤ n / q :=
  Nat.div_pos (Nat.le_of_dvd (by omega) hqn) hq.pos

lemma div_prime_lt {n q : ℕ} (hn : 1 ≤ n) (hq : q.Prime) : n / q < n :=
  Nat.div_lt_self (by omega) hq.one_lt

/-- **Covering frame: uniqueness.** -/
theorem cover_unique {v : ℕ → Fin k → Bool} (hv : CoverAdm F v) :
    ∀ n, 1 ≤ n → v n = F^[cardFactors n + 1] (fun _ => true) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [hv n hn, Function.iterate_succ_apply']
    congr 1
    by_cases h1 : n = 1
    · subst h1
      funext i
      simp only [cardFactors_one, Function.iterate_zero, id_eq, decide_eq_true_eq]
      intro q hq hq1
      exact absurd (Nat.le_of_dvd one_pos hq1) (by have := hq.two_le; omega)
    · obtain ⟨q0, hq0, hq0n⟩ := Nat.exists_prime_and_dvd h1
      funext i
      have key : ∀ q, q.Prime → q ∣ n → v (n / q) = F^[cardFactors n] (fun _ => true) := by
        intro q hq hqn
        rw [ih (n / q) (div_prime_lt hn hq) (div_prime_pos hn hq hqn),
          cardFactors_div_prime hn hq hqn]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro h
        have := h q0 hq0 hq0n
        rwa [key q0 hq0 hq0n] at this
      · intro h q hq hqn
        rw [key q hq hqn]; exact h

/-- **Covering frame: existence.** -/
theorem cover_exists :
    CoverAdm F (fun n => F^[cardFactors n + 1] (fun _ => true)) := by
  intro n hn
  dsimp only
  rw [Function.iterate_succ_apply']
  congr 1
  funext i
  by_cases h1 : n = 1
  · subst h1
    simp only [cardFactors_one, Function.iterate_zero, id_eq]
    symm; simp only [decide_eq_true_eq]
    intro q hq hq1
    exact absurd (Nat.le_of_dvd one_pos hq1) (by have := hq.two_le; omega)
  · obtain ⟨q0, hq0, hq0n⟩ := Nat.exists_prime_and_dvd h1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h q hq hqn
      rw [cardFactors_div_prime hn hq hqn]; exact h
    · intro h
      have := h q0 hq0 hq0n
      rwa [cardFactors_div_prime hn hq0 hq0n] at this

/-- The modal liar `φ ↔ ¬□φ` (one sentence). -/
def liarNet : (Fin 1 → Bool) → (Fin 1 → Bool) := fun b i => !b i

lemma liar_iterate (m : ℕ) : (liarNet^[m] (fun _ => true)) 0 = decide (Even m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    simp only [liarNet, ih, Nat.even_add_one]
    cases h : decide (Even m) <;> simp_all

/-- **Modal liar on the covering frame = Liouville.** -/
theorem cover_liar {v : ℕ → Fin 1 → Bool} (hv : CoverAdm liarNet v) (n : ℕ) (hn : 1 ≤ n) :
    v n 0 = true ↔ LiarSieve.lam n = -1 := by
  rw [cover_unique liarNet hv n hn, liar_iterate]
  simp only [decide_eq_true_eq, Nat.even_add_one, Nat.not_even_iff_odd, LiarSieve.lam]
  constructor
  · intro h; exact h.neg_one_pow
  · intro h
    rcases Nat.even_or_odd (cardFactors n) with he | ho
    · rw [he.neg_one_pow] at h; norm_num at h
    · exact ho

/-! ## The transitive (GL) frame -/

lemma cardFactors_lt_of_proper {d n : ℕ} (hn : 1 ≤ n) (hd : d ∣ n) (hlt : d < n) :
    cardFactors d < cardFactors n := by
  obtain ⟨e, rfl⟩ := hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hn
  have he0 : e ≠ 0 := by rintro rfl; simp at hn
  have he1 : e ≠ 1 := by rintro rfl; simp at hlt
  rw [cardFactors_mul hd0 he0]
  have : 0 < cardFactors e := (cardFactors_pos_iff_one_lt).mpr (by omega)
  omega

/-- Every value `j < Ω n` is taken by a proper divisor. -/
lemma exists_proper_divisor (n : ℕ) (hn : 1 ≤ n) :
    ∀ j < cardFactors n, ∃ d, d ∣ n ∧ d < n ∧ cardFactors d = j := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj
    have h1 : n ≠ 1 := by rintro rfl; simp at hj
    obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd h1
    have hc := cardFactors_div_prime hn hq hqn
    have hlt := div_prime_lt hn hq
    by_cases hj' : j = cardFactors (n / q)
    · exact ⟨n / q, Nat.div_dvd_of_dvd hqn, hlt, hj'.symm⟩
    · obtain ⟨d, hd, hdlt, hdj⟩ :=
        ih (n / q) hlt (div_prime_pos hn hq hqn) j (by omega)
      exact ⟨d, hd.trans (Nat.div_dvd_of_dvd hqn), hdlt.trans hlt, hdj⟩

/-- **`Ω` is a p-morphism**: GL-admissible assignments depend only on `Ω`. -/
theorem gl_pmorphism {v : ℕ → Fin k → Bool} (hv : GLAdm F v) :
    ∀ j n m, 1 ≤ n → 1 ≤ m → cardFactors n = j → cardFactors m = j → v n = v m := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have side : ∀ n m, 1 ≤ n → 1 ≤ m → cardFactors n = j → cardFactors m = j →
        ∀ i, (∀ d, d ∣ n → d < n → v d i = true) → (∀ d, d ∣ m → d < m → v d i = true) := by
      intro n m hn hm hnj hmj i h d hd hdlt
      have hdm : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hlt := cardFactors_lt_of_proper hm hd hdlt
      obtain ⟨d', hd', hd'lt, hd'j⟩ :=
        exists_proper_divisor n hn (cardFactors d) (by omega)
      have hd'1 : 1 ≤ d' := Nat.pos_of_dvd_of_pos hd' (by omega)
      rw [ih (cardFactors d) (by omega) d d' hdm hd'1 rfl hd'j]
      exact h d' hd' hd'lt
    intro n m hn hm hnj hmj
    rw [hv n hn, hv m hm]
    congr 1
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨side n m hn hm hnj hmj i, side m n hm hn hmj hnj i⟩

/-- Box vector at `n`. -/
noncomputable def box (v : ℕ → Fin k → Bool) (n : ℕ) : Fin k → Bool :=
  fun i => decide (∀ d, d ∣ n → d < n → v d i = true)

lemma box_antitone {v : ℕ → Fin k → Bool} (hv : GLAdm F v) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hle : cardFactors n ≤ cardFactors m) (i : Fin k) :
    box v m i = true → box v n i = true := by
  simp only [box, decide_eq_true_eq]
  intro h d hd hdlt
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hlt := cardFactors_lt_of_proper hn hd hdlt
  obtain ⟨d', hd', hd'lt, hd'j⟩ := exists_proper_divisor m hm (cardFactors d) (by omega)
  have hd'1 : 1 ≤ d' := Nat.pos_of_dvd_of_pos hd' (by omega)
  rw [gl_pmorphism F hv (cardFactors d) d d' hd1 hd'1 rfl hd'j]
  exact h d' hd' hd'lt

lemma antitone_eventually_const (c : ℕ → ℕ) (hc : Antitone c) :
    ∃ K, ∀ j, K ≤ j → c j = c K := by
  have hex : ∃ x, ∃ j, c j = x := ⟨c 0, 0, rfl⟩
  obtain ⟨K, hK⟩ := Nat.find_spec hex
  refine ⟨K, fun j hj => le_antisymm (hK ▸ hc hj) ?_⟩
  rw [hK]
  exact Nat.find_min' hex ⟨j, rfl⟩

/-- **GL-assignments are eventually constant in `Ω`.** -/
theorem gl_eventually_const {v : ℕ → Fin k → Bool} (hv : GLAdm F v) :
    ∃ K, ∀ n m, 1 ≤ n → 1 ≤ m → K ≤ cardFactors n → K ≤ cardFactors m → v n = v m := by
  let c : ℕ → ℕ := fun j => (Finset.univ.filter (fun i => box v (2 ^ j) i = true)).card
  have hpow : ∀ j, cardFactors (2 ^ j) = j := fun j => cardFactors_apply_prime_pow Nat.prime_two
  have hpos : ∀ j, 1 ≤ 2 ^ j := fun j => Nat.one_le_two_pow
  have hc : Antitone c := by
    intro a b hab
    apply Finset.card_le_card
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact box_antitone F hv (hpos a) (hpos b) (by rw [hpow, hpow]; exact hab) i
  obtain ⟨K, hK⟩ := antitone_eventually_const c hc
  have hbox : ∀ j, K ≤ j → box v (2 ^ j) = box v (2 ^ K) := by
    intro j hj
    have hsub : Finset.univ.filter (fun i => box v (2 ^ j) i = true) ⊆
        Finset.univ.filter (fun i => box v (2 ^ K) i = true) := by
      intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact box_antitone F hv (hpos K) (hpos j) (by rw [hpow, hpow]; exact hj) i
    have heq := Finset.eq_of_subset_of_card_le hsub (by have := hK j hj; simp only [c] at this; omega)
    funext i
    have := congrArg (fun s => i ∈ s) heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
    exact Bool.eq_iff_iff.mpr this
  have hv2 : ∀ n, 1 ≤ n → K ≤ cardFactors n → v n = v (2 ^ K) := by
    intro n hn hK'
    rw [gl_pmorphism F hv (cardFactors n) n (2 ^ cardFactors n) hn (hpos _) rfl (hpow _),
      hv _ (hpos _), hv _ (hpos _)]
    exact congrArg F (hbox _ hK')
  refine ⟨K, fun n m hn hm hKn hKm => ?_⟩
  rw [hv2 n hn hKn, hv2 m hm hKm]

/-- **Modal liar on the GL-frame: `¬□⊥`, i.e. `n ≠ 1`.** -/
theorem gl_liar {v : ℕ → Fin 1 → Bool} (hv : GLAdm liarNet v) (n : ℕ) (hn : 1 ≤ n) :
    v n 0 = true ↔ n ≠ 1 := by
  have h1 : v 1 0 = false := by
    rw [hv 1 le_rfl]
    simp only [liarNet, Bool.not_eq_false', decide_eq_true_eq]
    intro d hd hlt
    obtain rfl : d = 0 := by omega
    simp at hd
  constructor
  · rintro h rfl; rw [h1] at h; exact absurd h (by simp)
  · intro hne
    have h1n : 1 < n := by omega
    rw [hv n hn]
    simp only [liarNet, Bool.not_eq_true', decide_eq_false_iff_not, not_forall]
    exact ⟨1, one_dvd n, h1n, by rw [h1]; simp⟩

end ModalDivisor
