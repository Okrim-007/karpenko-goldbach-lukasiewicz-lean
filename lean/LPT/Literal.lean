import LPT.Karpenko
import LPT.ModalDivisor

/-!
# The literal reading of Karpenko's §VII.5

`impL` is Karpenko's even-numbers implication `→e` (§VII.3) with the literal modification of
§VII.5: in clauses (ii) and (iv) the value is `n` whenever `x` or `y` is prime.

**Theorem (`lit_taut_iff`).** For `n ≥ 3` the literal matrix `⟨{0,…,n}, ~, →L, {n}⟩` has a
tautology iff `n` is even or `Ω(n) ≤ 2`.

So the literal reading does not detect Goldbach pairs either. It detects whether the odd number
`n` has at most two prime factors, counted with multiplicity.

* Obstruction (`lit_no_taut`): if `n = d·m` with `d` composite and `m ≥ 3` odd, the set of
  multiples of `d` in `(0,n)` contains no prime and no liar, and is closed.
* Sufficiency: one-generator lemma (`litTaut_iff_reaches`) + Euclid by subtraction. Every
  `0 < v < n` generates `g = gcd(v,n)`. If `n` is odd, `g` is `1` (then `2` is generated) or a
  prime, and `p →L p = n`. If `n` is even, either the liar `n/2` is a multiple of `g`, or
  `(g, n-g)` is a same-parity pair, and Łukasiewicz's clause gives `n`.
-/

namespace Literal
open Karpenko ArithmeticFunction

/-- Literal reading of Karpenko's `→G` (§VII.5) on `V = {0,…,n}`. -/
def impL (n x y : ℕ) : ℕ :=
  if 0 < x ∧ x < y ∧ y < n then
    if x + y < n then x                                                        -- (i)
    else if x + y = n then
      (if x % 2 ≠ y % 2 then (if x.Prime ∨ y.Prime then n else x)              -- (ii) literal
       else n)                                                                 -- (v), x < y
    else y                                                                     -- (iii)
  else if 0 < x ∧ x = y ∧ y < n ∧ x + y ≠ n then
    (if x.Prime then n else y)                                                 -- (iv) literal
  else if x ≤ y then n else n - x + y                                          -- (v) Łukasiewicz

def evalL (n : ℕ) (ρ : ℕ → ℕ) : Fm → ℕ
  | .var i => ρ i
  | .neg a => n - evalL n ρ a
  | .imp a b => impL n (evalL n ρ a) (evalL n ρ b)

def TautL (n : ℕ) (φ : Fm) : Prop := ∀ ρ : ℕ → ℕ, (∀ i, ρ i ≤ n) → evalL n ρ φ = n

/-! ## Obstruction -/

/-- the blocking set: multiples of `d` in `(0,n)` -/
def InT (n d x : ℕ) : Prop := 0 < x ∧ x < n ∧ d ∣ x

lemma not_prime_of_dvd {d x : ℕ} (hd1 : 1 < d) (hdp : ¬ d.Prime) (hdx : d ∣ x) :
    ¬ x.Prime := by
  intro hx
  rcases hx.eq_one_or_self_of_dvd d hdx with h | h
  · omega
  · exact hdp (h ▸ hx)

section
variable {n d : ℕ} (hodd : n % 2 = 1) (hdn : d ∣ n) (hd1 : 1 < d) (hdp : ¬ d.Prime)
include hodd hdn hd1 hdp

lemma impL_mem {x y : ℕ} (hx : InT n d x) (hy : InT n d y) : InT n d (impL n x y) := by
  obtain ⟨hx0, hxn, hdx⟩ := hx
  obtain ⟨hy0, hyn, hdy⟩ := hy
  have npx := not_prime_of_dvd hd1 hdp hdx
  have npy := not_prime_of_dvd hd1 hdp hdy
  have hxy2 : ∀ a b : ℕ, a + b = n → a % 2 ≠ b % 2 := by intro a b h; omega
  unfold impL
  by_cases h1 : 0 < x ∧ x < y ∧ y < n
  · rw [if_pos h1]
    by_cases h2 : x + y < n
    · rw [if_pos h2]; exact ⟨hx0, hxn, hdx⟩
    rw [if_neg h2]
    by_cases h3 : x + y = n
    · rw [if_pos h3, if_pos (hxy2 x y h3), if_neg (by tauto)]; exact ⟨hx0, hxn, hdx⟩
    · rw [if_neg h3]; exact ⟨hy0, hyn, hdy⟩
  rw [if_neg h1]
  by_cases h4 : 0 < x ∧ x = y ∧ y < n ∧ x + y ≠ n
  · rw [if_pos h4, if_neg npx]; exact ⟨hy0, hyn, hdy⟩
  rw [if_neg h4]
  have hgt : y < x := by
    rcases lt_trichotomy x y with h | h | h
    · exact absurd ⟨hx0, h, hyn⟩ h1
    · exfalso; apply h4; refine ⟨hx0, h, hyn, ?_⟩; omega
    · exact h
  rw [if_neg (by omega)]
  refine ⟨by omega, by omega, ?_⟩
  have : n - x + y = (n - x) + y := rfl
  exact Nat.dvd_add (Nat.dvd_sub hdn hdx) hdy

lemma evalL_mem {ρ : ℕ → ℕ} (hρ : ∀ i, InT n d (ρ i)) : ∀ φ, InT n d (evalL n ρ φ)
  | .var i => hρ i
  | .neg a => by
      obtain ⟨h0, hn, hda⟩ := evalL_mem hρ a
      exact ⟨by simp only [evalL]; omega, by simp only [evalL]; omega,
        by simp only [evalL]; exact Nat.dvd_sub hdn hda⟩
  | .imp a b => impL_mem hodd hdn hd1 hdp (evalL_mem hρ a) (evalL_mem hρ b)

end

/-- If the odd number `n` has `Ω(n) ≥ 3`, the literal matrix has no tautology. -/
theorem lit_no_taut {n : ℕ} (hodd : n % 2 = 1) (hΩ : 3 ≤ cardFactors n) (φ : Fm) :
    ¬ TautL n φ := by
  intro hφ
  have hn1 : n ≠ 1 := by rintro rfl; simp at hΩ
  have hn0 : 1 ≤ n := by omega
  obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd hn1
  have hc := ModalDivisor.cardFactors_div_prime hn0 hq hqn
  have hdn : n / q ∣ n := Nat.div_dvd_of_dvd hqn
  have hd1 : 1 < n / q := (cardFactors_pos_iff_one_lt).mp (by omega)
  have hdp : ¬ (n / q).Prime := by
    intro h; rw [cardFactors_apply_prime h] at hc; omega
  have hdlt : n / q < n := Nat.div_lt_self (by omega) hq.one_lt
  obtain ⟨_, hlt, _⟩ := evalL_mem hodd hdn hd1 hdp (ρ := fun _ => n / q)
    (fun _ => ⟨by omega, hdlt, dvd_rfl⟩) φ
  have := hφ (fun _ => n / q) (fun _ => hdlt.le)
  omega

/-! ## One-generator lemma and Euclid for `impL` -/

lemma impL_le {n x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) : impL n x y ≤ n := by
  unfold impL; split_ifs <;> omega

lemma impL_zero_left (n y : ℕ) : impL n 0 y = n := by
  unfold impL; split_ifs <;> omega

lemma impL_n_right {n x : ℕ} (hx : x ≤ n) : impL n x n = n := by
  unfold impL; split_ifs <;> omega

/-- replace every variable by `var 0` -/
def collapse : Fm → Fm
  | .var _ => .var 0
  | .neg a => .neg (collapse a)
  | .imp a b => .imp (collapse a) (collapse b)

lemma evalL_collapse (n : ℕ) (ρ : ℕ → ℕ) :
    ∀ φ : Fm, evalL n ρ (collapse φ) = evalL n (fun _ => ρ 0) φ
  | .var _ => rfl
  | .neg a => by simp only [collapse, evalL, evalL_collapse n ρ a]
  | .imp a b => by simp only [collapse, evalL, evalL_collapse n ρ a, evalL_collapse n ρ b]

/-- `x` lies in the subalgebra generated by `v` -/
def Gen (n v x : ℕ) : Prop := ∃ φ : Fm, evalL n (fun _ => v) φ = x

/-- **One-generator lemma** for the literal matrix. -/
theorem litTaut_iff_reaches (n : ℕ) : (∃ φ, TautL n φ) ↔ ∀ v ≤ n, Gen n v n := by
  constructor
  · rintro ⟨φ, hφ⟩ v hv
    exact ⟨φ, hφ _ (fun _ => hv)⟩
  · intro h
    have key : ∀ k, ∃ φ : Fm, ∀ v, v ≤ k → v ≤ n → evalL n (fun _ => v) φ = n := by
      intro k
      induction k with
      | zero =>
        refine ⟨.neg (.var 0), fun v hv _ => ?_⟩
        have : v = 0 := by omega
        subst this; simp [evalL]
      | succ k ih =>
        obtain ⟨φ, hφ⟩ := ih
        by_cases hk : k + 1 ≤ n
        · obtain ⟨ψ, hψ⟩ := h (k + 1) hk
          refine ⟨.imp (.neg ψ) φ, fun v hv hvn => ?_⟩
          show impL n (n - evalL n (fun _ => v) ψ) (evalL n (fun _ => v) φ) = n
          rcases Nat.lt_or_ge v (k + 1) with hlt | hge
          · rw [hφ v (by omega) hvn]; exact impL_n_right (Nat.sub_le _ _)
          · have : v = k + 1 := by omega
            subst this; rw [hψ, Nat.sub_self]; exact impL_zero_left _ _
        · exact ⟨φ, fun v hv hvn => hφ v (by omega) hvn⟩
    obtain ⟨φ, hφ⟩ := key n
    refine ⟨collapse φ, fun ρ hρ => ?_⟩
    rw [evalL_collapse]; exact hφ _ (hρ 0) (hρ 0)

lemma gen_self (n v : ℕ) : Gen n v v := ⟨.var 0, rfl⟩

lemma gen_neg {n v x : ℕ} (h : Gen n v x) : Gen n v (n - x) := by
  obtain ⟨φ, hφ⟩ := h; exact ⟨.neg φ, by simp only [evalL, hφ]⟩

lemma gen_imp {n v x y : ℕ} (hx : Gen n v x) (hy : Gen n v y) : Gen n v (impL n x y) := by
  obtain ⟨φ, hφ⟩ := hx; obtain ⟨ψ, hψ⟩ := hy
  exact ⟨.imp φ ψ, by simp only [evalL, hφ, hψ]⟩

/-- subtraction: `~(x → y) = x − y` for `0 < y < x < n` (Łukasiewicz clause) -/
lemma gen_sub {n v x y : ℕ} (hx : Gen n v x) (hy : Gen n v y) (_hy0 : 0 < y) (hyx : y < x)
    (hxn : x < n) : Gen n v (x - y) := by
  have h := gen_neg (gen_imp hx hy)
  have : impL n x y = n - x + y := by unfold impL; split_ifs <;> omega
  rw [this] at h
  convert h using 1; omega

lemma gen_gcd {n v : ℕ} : ∀ s a b, a + b ≤ s → 0 < a → 0 < b → a < n → b < n →
    Gen n v a → Gen n v b → Gen n v (Nat.gcd a b) := by
  intro s
  induction s with
  | zero => intro a b h ha; omega
  | succ s ih =>
    intro a b hs ha hb han hbn hga hgb
    rcases lt_trichotomy a b with hab | rfl | hab
    · have := ih a (b - a) (by omega) ha (by omega) han (by omega) hga (gen_sub hgb hga ha hab hbn)
      rwa [Nat.gcd_sub_self_right hab.le] at this
    · rwa [Nat.gcd_self]
    · have := ih (a - b) b (by omega) (by omega) hb (by omega) hbn (gen_sub hga hgb hb hab han) hgb
      rwa [Nat.gcd_sub_self_left hab.le] at this

lemma gen_mul {n v g : ℕ} (hg : Gen n v g) (hg0 : 0 < g) :
    ∀ j, 1 ≤ j → j * g < n → Gen n v (j * g) := by
  have key : ∀ j, 1 ≤ j → j * g < n → Gen n v (n - j * g) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa using gen_neg hg
      · have e1 : (j + 1) * g = j * g + g := Nat.succ_mul j g
        have e2 : 0 < j * g := Nat.mul_pos hj0 hg0
        have h1 := ih hj0 (by omega)
        have h2 := gen_sub h1 hg hg0 (by omega) (by omega)
        convert h2 using 1
        rw [Nat.succ_mul]; omega
  intro j hj hjn
  have := gen_neg (key j hj hjn)
  convert this using 1; omega

/-! ## Sufficiency -/

/-- `p →L p = n` for a prime `p < n` when `n` is odd -/
lemma impL_prime_self {n p : ℕ} (hodd : n % 2 = 1) (hp : p.Prime) (hpn : p < n) :
    impL n p p = n := by
  have hp0 := hp.pos
  unfold impL
  rw [if_neg (by omega), if_pos ⟨hp0, rfl, hpn, by omega⟩, if_pos hp]

/-- proper divisors `> 1` of a number with `Ω ≤ 2` are prime -/
lemma prime_of_proper_dvd {n g : ℕ} (hΩ : cardFactors n ≤ 2) (hgn : g ∣ n) (hg1 : 1 < g)
    (hgl : g < n) : g.Prime := by
  have hlt := ModalDivisor.cardFactors_lt_of_proper (by omega) hgn hgl
  have hpos : 0 < cardFactors g := (cardFactors_pos_iff_one_lt).mpr hg1
  exact cardFactors_eq_one_iff_prime.mp (by omega)

theorem lit_taut_of {n : ℕ} (hn : 3 ≤ n) (h : Even n ∨ cardFactors n ≤ 2) : ∃ φ, TautL n φ := by
  rw [litTaut_iff_reaches]
  intro v hv
  rcases Nat.eq_zero_or_pos v with rfl | hv0
  · exact ⟨.neg (.var 0), by simp [evalL]⟩
  rcases Nat.lt_or_ge v n with hvn | hvn
  swap
  · have : v = n := by omega
    subst this; exact gen_self v v
  set g := Nat.gcd v n with hgdef
  have hgen : Gen n v g := by
    have := gen_gcd (n := n) (v := v) (v + (n - v)) v (n - v) le_rfl hv0 (by omega)
      hvn (by omega) (gen_self n v) (gen_neg (gen_self n v))
    rwa [Nat.gcd_sub_self_right hvn.le] at this
  have hgn : g ∣ n := Nat.gcd_dvd_right v n
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left n hv0
  have hgl : g < n := lt_of_le_of_lt (Nat.le_of_dvd hv0 (Nat.gcd_dvd_left v n)) hvn
  obtain ⟨N, hN⟩ := hgn
  rcases Nat.even_or_odd n with hev | hodd
  · -- n even
    rcases Nat.even_or_odd N with ⟨t, ht⟩ | ⟨t, ht⟩
    · -- the liar n/2 = t·g is generated, and n/2 → n/2 = n
      have ht0 : 1 ≤ t := by
        rcases Nat.eq_zero_or_pos t with rfl | h
        · simp at ht; rw [ht] at hN; omega
        · exact h
      have hlt : t * g < n := by rw [hN, ht]; nlinarith
      have hl := gen_imp (gen_mul hgen hg0 t ht0 hlt) (gen_mul hgen hg0 t ht0 hlt)
      have : impL n (t * g) (t * g) = n := by
        have : t * g + t * g = n := by rw [hN, ht]; ring
        unfold impL; split_ifs <;> omega
      rw [this] at hl; exact hl
    · -- N odd, so g is even and (g, n - g) is a same-parity pair with g < n - g
      have ht0 : 1 ≤ t := by
        rcases Nat.eq_zero_or_pos t with rfl | h
        · simp at ht; rw [ht, mul_one] at hN; omega
        · exact h
      have hgev : g % 2 = 0 := by
        obtain ⟨r, hr⟩ := hev
        rcases Nat.even_or_odd g with ⟨s, hs⟩ | ⟨s, hs⟩
        · omega
        · exfalso
          have : n = (2 * s + 1) * (2 * t + 1) := by rw [hN, hs, ht]
          have : n % 2 = 1 := by rw [this]; simp [Nat.mul_mod, Nat.add_mod]
          omega
      have h3g : 3 * g ≤ n := by rw [hN, ht]; nlinarith
      have hl := gen_imp hgen (gen_neg hgen)
      have : impL n g (n - g) = n := by
        have hpar : g % 2 = (n - g) % 2 := by
          obtain ⟨r, hr⟩ := hev; omega
        unfold impL
        rw [if_pos ⟨hg0, by omega, by omega⟩, if_neg (by omega), if_pos (by omega),
          if_neg (by omega)]
      rw [this] at hl; exact hl
  · -- n odd, hence Ω(n) ≤ 2
    have hΩ : cardFactors n ≤ 2 := by
      rcases h with h | h
      · exact absurd h (Nat.not_even_iff_odd.mpr hodd)
      · exact h
    have hodd' : n % 2 = 1 := Nat.odd_iff.mp hodd
    rcases Nat.lt_or_ge 1 g with hg1 | hg1
    · -- g is a prime
      have hp := prime_of_proper_dvd hΩ ⟨N, hN⟩ hg1 hgl
      have hl := gen_imp hgen hgen
      rw [impL_prime_self hodd' hp hgl] at hl; exact hl
    · -- g = 1: then 2 is generated
      have hg : g = 1 := by omega
      have h2 := gen_mul hgen hg0 2 (by norm_num) (by rw [hg]; omega)
      rw [hg, mul_one] at h2
      have hl := gen_imp h2 h2
      rw [impL_prime_self hodd' Nat.prime_two (by omega)] at hl; exact hl

/-- **Literal reading of Karpenko's §VII.5.** For `n ≥ 3` the literal matrix has a tautology
iff `n` is even or `Ω(n) ≤ 2`. -/
theorem lit_taut_iff (n : ℕ) (hn : 3 ≤ n) :
    (∃ φ, TautL n φ) ↔ Even n ∨ cardFactors n ≤ 2 := by
  constructor
  · rintro ⟨φ, hφ⟩
    by_contra hc
    push_neg at hc
    obtain ⟨hne, hΩ⟩ := hc
    have hodd : n % 2 = 1 := Nat.odd_iff.mp hne
    exact lit_no_taut hodd (by omega) φ hφ
  · exact lit_taut_of hn

end Literal
