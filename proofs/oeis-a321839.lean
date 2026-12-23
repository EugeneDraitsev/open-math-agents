import OMAStatements.S_oeis_a321839

-- Problem: oeis-a321839
-- Upstream: https://oeis.org/A321839
-- Credit: @EugeneDraitsev

/-!
A proof of Mikhail Smirnov's conjecture starting directly from the words
in Alois P. Heinz's definition. No table of coefficients is assumed.

After the first two letters of the alphabet are present, the two differences
of adjacent counts, shifted by one, describe a walk in a quadrant. The
generating function of its continuations factors into two simple gap terms.
We subtract binary continuations and handle missing letters separately. This
expresses the series in two quadratic extensions and yields the given quartic.
-/

namespace Ternary

open OMA.S_oeis_a321839 PowerSeries Finset
open scoped Classical
noncomputable section

abbrev R := PowerSeries ℚ
abbrev State := Fin 3 → ℕ
abbrev Word (n : ℕ) := Fin n → Fin 3

def bump (s : State) (b : Fin 3) : State :=
  fun i => s i + if b = i then 1 else 0

def ok (s : State) {n : ℕ} (w : Word n) : Prop :=
  (∀ i, 0 < s i + pref w n i) ∧ ∀ t ≤ n, ordered (fun i => s i + pref w t i)

def cnt (s : State) (n : ℕ) : ℚ :=
  ∑ w : Word n, if ok s w then 1 else 0

def g (x y z : ℕ) : R := PowerSeries.mk (cnt ![x,y,z])

lemma origin : (PowerSeries.mk fun n => (a n : ℚ)) = g 0 0 0 := by
  ext n
  rw [g, coeff_mk, coeff_mk, cnt, sum_boole, a, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hv : (![0,0,0] : State) = fun _ => 0 := by funext i; fin_cases i <;> rfl
  congr 2
  apply filter_congr
  intro w _
  simp only [hv, ok, good, zero_add]

lemma next_pref {n : ℕ} (b : Fin 3) (w : Word n) (t : ℕ) (i : Fin 3) :
    pref (Fin.cons b w : Word (n+1)) (t+1) i = (if b = i then 1 else 0) + pref w t i := by
  rw [pref, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.zero_lt_succ, Fin.cons_zero, true_and, Fin.val_succ,
    Nat.succ_lt_succ_iff, Fin.cons_succ, pref]

lemma next_ok (s : State) {n : ℕ} (b : Fin 3) (w : Word n) :
    ok s (Fin.cons b w : Word (n+1)) ↔ ordered s ∧ ok (bump s b) w := by
  have shift (t : ℕ) :
      (fun i => s i + pref (Fin.cons b w : Word (n+1)) (t+1) i) =
        (fun i => bump s b i + pref w t i) := by
    funext i
    rw [next_pref, bump, add_assoc]
  constructor
  · rintro ⟨h, p⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [pref] using p 0 (Nat.zero_le _)
    · intro i
      simpa only [next_pref, bump, add_assoc] using h i
    · intro t ht
      rw [← shift]
      exact p (t+1) (Nat.succ_le_succ ht)
  · rintro ⟨h, p, q⟩
    constructor
    · intro i
      simpa only [next_pref, bump, add_assoc] using p i
    · rintro (_|t) ht
      · simpa [pref] using h
      · rw [shift]
        exact q t (Nat.le_of_succ_le_succ ht)

lemma cnt_succ (s : State) (n : ℕ) :
    cnt s (n+1) = if ordered s then ∑ b : Fin 3, cnt (bump s b) n else 0 := by
  unfold cnt
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => Fin 3), Fintype.sum_prod_type]
  by_cases h : ordered s
  · rw [if_pos h]
    refine sum_congr rfl fun b _ => sum_congr rfl fun w _ => ?_
    change (if ok s (Fin.cons b w : Word (n+1)) then (1 : ℚ) else 0) = _
    simp only [next_ok, h, true_and]
  · rw [if_neg h]
    refine sum_eq_zero fun b _ => sum_eq_zero fun w _ => ?_
    change (if ok s (Fin.cons b w : Word (n+1)) then (1 : ℚ) else 0) = _
    simp only [next_ok, h, false_and, if_false]

def valid (x y z : ℕ) : Prop :=
  (x = 0 ∨ y ≤ x) ∧ (x = 0 ∨ z ≤ x) ∧ (y = 0 ∨ z ≤ y)

lemma ordered_xyz (x y z : ℕ) : ordered ![x,y,z] ↔ valid x y z := by
  constructor
  · intro h
    exact ⟨h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)⟩
  · rintro ⟨a1, a2, a3⟩ i j h
    fin_cases i <;> fin_cases j <;> first | exact a1 | exact a2 | exact a3 | exact False.elim (by revert h; decide)

/-- Extend a prefix by one letter, keeping the terminal case separate. -/
lemma equation (x y z : ℕ) :
    g x y z = if valid x y z then
      (if 0 < x ∧ 0 < y ∧ 0 < z then 1 else 0) +
        X * (g (x+1) y z + g x (y+1) z + g x y (z+1)) else 0 := by
  let s : State := ![x,y,z]
  have b0 : bump s 0 = ![x+1,y,z] := by funext i; fin_cases i <;> rfl
  have b1 : bump s 1 = ![x,y+1,z] := by funext i; fin_cases i <;> rfl
  have b2 : bump s 2 = ![x,y,z+1] := by funext i; fin_cases i <;> rfl
  have hz : cnt s 0 = if valid x y z ∧ (0 < x ∧ 0 < y ∧ 0 < z) then 1 else 0 := by
    rw [cnt, Fintype.sum_unique]
    have he (w : Word 0) : ok s w ↔ valid x y z ∧ (0 < x ∧ 0 < y ∧ 0 < z) := by
      have hh : (∀ i, 0 < s i) ↔ 0 < x ∧ 0 < y ∧ 0 < z := by
        constructor
        · intro h; exact ⟨h 0, h 1, h 2⟩
        · rintro ⟨a1, a2, a3⟩ i; fin_cases i <;> assumption
      simp only [ok, pref, Finset.univ_eq_empty, sum_empty, add_zero, hh, Nat.le_zero,
        forall_eq, s, ordered_xyz, and_comm]
    simp only [he]
  ext n
  change coeff n (PowerSeries.mk (cnt s)) = _
  rw [coeff_mk]
  cases n with
  | zero =>
    rw [hz]
    split_ifs <;> simp_all only [map_add, coeff_zero_X_mul, add_zero, map_zero,
      coeff_one, if_true, and_true, and_false, false_and]
    tauto
  | succ n =>
    rw [cnt_succ, Fin.sum_univ_three, b0, b1, b2, show ordered s ↔ _ from ordered_xyz x y z]
    split_ifs <;> simp only [g, map_add, coeff_succ_X_mul, coeff_mk, map_zero, zero_add,
      coeff_one, Nat.succ_ne_zero, if_false]

-- A common construction of the two small roots. The coefficients in a product
-- multiplied by X only use lower indices, so no convergence is needed.
def branch (b : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => (if n = 0 then 1 else 0) + b * branch b n +
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).attach,
        branch b p.val.1 * branch b p.val.2
termination_by n => n
decreasing_by
  all_goals first | omega | (have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.property; omega)

lemma roots : ∃ c d : PowerSeries ℚ, c = X*(1+c+c^2) ∧ d = X*(1+d^2) := by
  refine ⟨PowerSeries.mk (branch 1), PowerSeries.mk (branch 0), ?_, ?_⟩
  all_goals
    ext n
    cases n with
    | zero => rw [coeff_zero_X_mul, coeff_mk, branch]
    | succ n =>
      rw [coeff_mk, branch, coeff_succ_X_mul]
      simp only [map_add, coeff_one, coeff_mk, sq, coeff_mul, one_mul, zero_mul, add_zero]
      rw [← Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal n)]

-- Positive counters give a walk in two adjacent gaps. The shift by one
-- makes a forbidden step land at gap zero, where the proposed answer vanishes.
def F (c : R) (i j : ℕ) : R :=
  (1-c^i)*(1-c^j)*(1-3*X)⁻¹

def B (d : R) (i : ℕ) : R :=
  (1-d^i)*(1-2*X)⁻¹

lemma q3 : (1-3*X : R)*(1-3*X)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

lemma q2 : (1-2*X : R)*(1-2*X)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

lemma f_step {c : R} (hc : c = X*(1+c+c^2)) (i j : ℕ) :
    F c (i+1) (j+1) =
      1 + X*(F c (i+2) (j+1) + F c i (j+2) + F c (i+1) j) := by
  simp only [F, pow_succ]
  linear_combination q3 + ((-c^i - c^j + c^i*c^j*c) * (1-3*X)⁻¹) * hc

lemma b_step {d : R} (hd : d = X*(1+d^2)) (i : ℕ) :
    B d (i+1) = 1 + X*(B d (i+2) + B d i) := by
  simp only [B, pow_succ]
  linear_combination q2 - (d^i * (1-2*X)⁻¹) * hd

-- Subtract exactly the continuations that never use the third letter.
def H (c d : R) (x y z : ℕ) : R :=
  F c (x+1-y) (y+1-z) - if z = 0 then B d (x+1-y) else 0

lemma h_step {c d : R} (hc : c = X*(1+c+c^2)) (hd : d = X*(1+d^2))
    {x y z : ℕ} (hy : 0 < y) (hyx : y ≤ x) (hzy : z ≤ y) :
    H c d x y z = (if 0 < x ∧ 0 < y ∧ 0 < z then 1 else 0) +
      X*(H c d (x+1) y z + H c d x (y+1) z + H c d x y (z+1)) := by
  unfold H
  rw [show x+1-y=x-y+1 by omega, show y+1-z=y-z+1 by omega,
      show x+1+1-y=x-y+2 by omega, show x+1-(y+1)=x-y by omega,
      show y+1+1-z=y-z+2 by omega, show y+1-(z+1)=y-z by omega,
      f_step hc (x-y) (y-z)]
  by_cases h : z = 0
  · have h0 : ¬(0 < x ∧ 0 < y ∧ 0 < z) := by omega
    simp only [if_pos h, if_neg h0, Nat.succ_ne_zero, if_false]
    rw [b_step hd (x-y)]
    ring
  · have h0 : 0 < x ∧ 0 < y ∧ 0 < z := by omega
    simp only [if_neg h, if_pos h0, Nat.succ_ne_zero, if_false, sub_zero]

lemma closed {c d : R} (hc : c = X*(1+c+c^2)) (hd : d = X*(1+d^2))
    (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) :
    g x y z = H c d x y z := by
  ext n
  induction n generalizing x y z with
  | zero =>
    rw [equation]
    by_cases h : y ≤ x ∧ z ≤ y
    · rw [if_pos (show valid x y z by unfold valid; omega), h_step hc hd hy h.1 h.2]
      simp only [map_add, coeff_zero_X_mul]
    · rw [if_neg (show ¬valid x y z by unfold valid; omega)]
      by_cases h1 : y ≤ x
      · simp [H, F, show y+1-z = 0 by omega, show z ≠ 0 by omega]
      · simp [H, F, B, show x+1-y = 0 by omega]
  | succ n ih =>
    rw [equation]
    by_cases h : y ≤ x ∧ z ≤ y
    · rw [if_pos (show valid x y z by unfold valid; omega), h_step hc hd hy h.1 h.2]
      simp only [map_add, coeff_succ_X_mul]
      rw [ih (x+1) y z (by omega) hy, ih x (y+1) z hx (by omega), ih x y (z+1) hx hy]
    · rw [if_neg (show ¬valid x y z by unfold valid; omega)]
      by_cases h1 : y ≤ x
      · simp [H, F, show y+1-z = 0 by omega, show z ≠ 0 by omega]
      · simp [H, F, B, show x+1-y = 0 by omega]

-- A missing letter can never be introduced after a later letter occurs twice.
def blocked (x y z : ℕ) : Prop :=
  (x ≤ 1 ∧ 2 ≤ y) ∨ (x ≤ 1 ∧ 2 ≤ z) ∨ (y ≤ 1 ∧ 2 ≤ z)

lemma dead (x y z : ℕ) (h : blocked x y z) : g x y z = 0 := by
  ext n
  unfold blocked at h
  induction n generalizing x y z with
  | zero =>
    rw [equation]
    split_ifs with hv hall
    · unfold valid at hv
      omega
    · rw [map_add, coeff_zero_X_mul, add_zero]
    · rfl
  | succ n ih =>
    rw [equation]
    by_cases hv : valid x y z
    · rw [if_pos hv]
      unfold valid at hv
      rw [if_neg (by omega), zero_add, coeff_succ_X_mul, map_add, map_add,
          ih (x+1) y z (by omega), ih x (y+1) z (by omega), ih x y (z+1) (by omega)]
      simp
    · rw [if_neg hv]

def I : R := (1-X)⁻¹
def J (c : R) : R := (1-X*c)⁻¹

lemma qI : (1-X)*I = 1 := PowerSeries.mul_inv_cancel _ (by simp)
lemma qJ (c : R) : (1-X*c)*J c = 1 := PowerSeries.mul_inv_cancel _ (by simp)

-- Contributions with only the first and third letters so far, and with
-- the third letter appearing before the second at some future step.
def L (c : R) (x : ℕ) := X*(1-c)*(1-3*X)⁻¹*(I-c^x*J c)
def W (c : R) (x : ℕ) := X^2*(1-c)*(1-3*X)⁻¹*(I^2-c^x*J c^2)

lemma l_step (c : R) (x : ℕ) : L c x = X*(L c (x+1) + F c x 1) := by
  unfold L F
  rw [pow_succ c x, pow_one]
  linear_combination (X*(1-c)*(1-3*X)⁻¹) * qI -
    (X*(1-c)*(1-3*X)⁻¹*c^x) * qJ c

lemma w_step (c : R) (x : ℕ) : W c x = X*(W c (x+1) + L c x) := by
  unfold W L
  rw [pow_succ c x]
  linear_combination (X^2*(1-c)*(1-3*X)⁻¹*I) * qI -
    (X^2*(1-c)*(1-3*X)⁻¹*c^x*J c) * qJ c

lemma on13 {c d : R} (hc : c = X*(1+c+c^2)) (hd : d = X*(1+d^2))
    (x : ℕ) (hx : 0 < x) : g x 0 1 = L c x := by
  have he (m : ℕ) (hm : 0 < m) : g m 0 1 = X*(g (m+1) 0 1 + F c m 1) := by
    rw [equation, if_pos (show valid m 0 1 by unfold valid; omega),
      if_neg (by omega), zero_add, closed hc hd m 1 1 hm (by decide),
      dead m 0 (1+1) (by unfold blocked; omega)]
    simp [H]
  ext n
  induction n generalizing x with
  | zero =>
    rw [he x hx, l_step c x, coeff_zero_X_mul, coeff_zero_X_mul]
  | succ n ih =>
    rw [he x hx, l_step c x, coeff_succ_X_mul, coeff_succ_X_mul, map_add, map_add,
      ih (x+1) (by omega)]

lemma h_axis {c d : R} (hc : c = X*(1+c+c^2)) (hd : d = X*(1+d^2)) (x : ℕ) :
    H c d x 0 0 = X*(H c d (x+1) 0 0 + H c d x 1 0) := by
  have hf := f_step hc x 0
  have hf0 : F c (x+1) 0 = 0 := by simp [F]
  rw [hf0] at hf
  simp only [H, Nat.sub_zero, Nat.add_sub_cancel, if_true]
  linear_combination hf - b_step hd x

lemma on1 {c d : R} (hc : c = X*(1+c+c^2)) (hd : d = X*(1+d^2))
    (x : ℕ) (hx : 0 < x) : g x 0 0 = H c d x 0 0 + W c x := by
  have he (m : ℕ) (hm : 0 < m) :
      g m 0 0 = X*(g (m+1) 0 0 + H c d m 1 0 + L c m) := by
    rw [equation, if_pos (show valid m 0 0 by unfold valid; omega), if_neg (by omega),
        zero_add, closed hc hd m 1 0 hm (by decide), on13 hc hd m hm]
  have hw (m : ℕ) : H c d m 0 0 + W c m =
      X*((H c d (m+1) 0 0 + W c (m+1)) + H c d m 1 0 + L c m) := by
    rw [h_axis hc hd m, w_step c m]
    ring
  ext n
  induction n generalizing x with
  | zero =>
    rw [he x hx, hw x, coeff_zero_X_mul, coeff_zero_X_mul]
  | succ n ih =>
    rw [he x hx, hw x, coeff_succ_X_mul, coeff_succ_X_mul, map_add, map_add,
      map_add, map_add, ih (x+1) (by omega)]

def formula (c d : R) :=
  F c 1 1 - B d 1 + X^2*(F c 1 2 - B d 1) + 2*X^3*F c 1 1 +
    X*W c 1 + X^2*L c 1

lemma total {c d : R} (hc : c = X*(1+c+c^2)) (hd : d = X*(1+d^2)) :
    g 0 0 0 = formula c d := by
  have h11 : g 1 1 1 = F c 1 1 := by
    rw [closed hc hd 1 1 1 (by decide) (by decide)]
    simp [H]
  have h10 : g 1 1 0 = F c 1 2 - B d 1 := by
    rw [closed hc hd 1 1 0 (by decide) (by decide)]
    simp [H]
  have h011 : g 0 1 1 = X*F c 1 1 := by
    rw [equation, if_pos (show valid 0 1 1 by unfold valid; omega), if_neg (by omega),
      zero_add, h11, dead 0 (1+1) 1 (by unfold blocked; omega),
      dead 0 1 (1+1) (by unfold blocked; omega), add_zero, add_zero]
  have h010 : g 0 1 0 = X*((F c 1 2 - B d 1) + X*F c 1 1) := by
    rw [equation, if_pos (show valid 0 1 0 by unfold valid; omega), if_neg (by omega),
      zero_add, h10, dead 0 (1+1) 0 (by unfold blocked; omega), add_zero, h011]
  have h001 : g 0 0 1 = X*(L c 1 + X*F c 1 1) := by
    rw [equation, if_pos (show valid 0 0 1 by unfold valid; omega), if_neg (by omega),
      zero_add, on13 hc hd 1 (by decide), h011, dead 0 0 (1+1) (by unfold blocked; omega),
      add_zero]
  have ht : F c 1 1 - B d 1 = X * H c d 1 0 0 := by
    have hz : H c d 0 1 0 = 0 := by simp [H, F, B]
    have ha := h_axis hc hd 0
    rw [hz, add_zero] at ha
    exact ha
  rw [equation, if_pos (show valid 0 0 0 by unfold valid; omega), if_neg (by omega),
    zero_add, on1 hc hd 1 (by decide), h010, h001, formula, ht]
  ring

def K (x : R) := (1+x)*(1-x)^2
def E (c : R) := I*J c + (1-X^2*c)*(I*J c)^2

lemma border (c : R) :
    X*W c 1 + X^2*L c 1 = X^3*F c 1 1 * E c := by
  have e1 : I - c*J c = (1-c)*I*J c := by
    linear_combination c * J c * qI - I * qJ c
  have e2 : I^2 - c*J c^2 = (1-c)*(1-X^2*c)*I^2*J c^2 := by
    linear_combination (c * J c^2 * ((1-X)*I+1)) * qI -
      (I^2 * ((1-X*c)*J c+1)) * qJ c
  simp only [W, L, F, E, pow_one, e1, e2]
  ring

lemma oneX : (1+X : R) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  simp at this

lemma e_cancel {c : R} (hc : c = X*(1+c+c^2)) : X*K X * E c = c+X := by
  have h : (1-X)*(1+X)*(I*J c) = 1+c := by
    linear_combination ((1+X)*J c)*qI + (1+c)*qJ c - J c * hc
  apply mul_left_cancel₀ oneX
  unfold K E
  linear_combination
    (X*(1-X)*(1+X) + X*(1-X^2*c)*((1-X)*(1+X)*(I*J c)+1+c)) * h +
      (c*X^2+X^2+X-1) * hc

lemma scaled {c d : R} (hc : c = X*(1+c+c^2)) (hd : d = X*(1+d^2)) :
    X*K X * g 0 0 0 =
      K X*c*(1+2*X^3+X^2*(1+c)) - X*K X*(1+X^2)*B d 1 + X^2*c*(c+X) := by
  have hf : X*F c 1 1 = c := by
    simp only [F, pow_one]
    linear_combination c * q3 - (1-3*X)⁻¹ * hc
  have hf' : F c 1 2 = (1+c)*F c 1 1 := by
    simp only [F, pow_one]
    ring
  rw [total hc hd, formula, hf', add_assoc _ (X*W c 1), border]
  linear_combination (K X * (1+2*X^3+X^2*(1+c)) + X^2*(c+X)) * hf +
    (X^3*F c 1 1) * e_cancel hc

-- Centering the two quadratic equations makes elimination biquadratic.
def P (x : R) :=
  (2*x-1)*(2*x^7-3*x^6+2*x^4-2*x^3+5*x^2-x-1)
def Q (x : R) :=
  (2*x-1)*(2*x^6-2*x^5-x^4+3*x^3-3*x^2+x+1)
def T (x : R) := -x * K x * (1+x^2)
def Z (x A : R) := 2*x^2*K x*(1-2*x)*A - P x

set_option maxHeartbeats 1500000 in
lemma center {c d : R} (hc : c = X*(1+c+c^2)) (hd : d = X*(1+d^2)) :
    Z X (g 0 0 0) = Q X*(1-X-2*X*c) + T X*(1-2*X*d) := by
  have h := scaled hc hd
  have hb : (1-2*X)*B d 1 = 1-d := by
    simp only [B, pow_one]
    linear_combination (1-d) * q2
  unfold Z P Q T
  unfold K at h ⊢
  linear_combination (2*X*(1-2*X)) * h -
    (2*X^2*(1+X)*(1-X)^2*(1+X^2)) * hb +
    (2*X^2*(2*X-1)*(X^3-X^2-X+2)) * hc

def U (x : R) := Q x ^ 2 * ((1+x)*(1-3*x))
def V (x : R) := T x ^ 2 * ((1+2*x)*(1-2*x))

-- Eliminate both square roots. The remaining factor is nonzero.
set_option maxHeartbeats 8000000 in
lemma expand_quartic (x A : R) :
    16*x^3*(1-2*x)^2*(c4 x*A^4+c3 x*A^3+c2 x*A^2+c1 x*A+c0 x) =
      Z x A^4 - 2*(U x + V x)*Z x A^2 + (U x - V x)^2 := by
  unfold c4 c3 c2 c1 c0 Z U V P Q T K
  ring

lemma quartic {c d : R} (hc : c = X*(1+c+c^2)) (hd : d = X*(1+d^2)) :
    let A := g 0 0 0
    Z X A^4 - 2*(U X + V X)*Z X A^2 + (U X - V X)^2 = 0 := by
  have hc' : (1-X-2*X*c)^2 = (1+X)*(1-3*X) := by
    linear_combination (-4*X) * hc
  have hd' : (1-2*X*d)^2 = (1+2*X)*(1-2*X) := by
    linear_combination (-4*X) * hd
  dsimp only
  rw [center hc hd, U, V, ← hc', ← hd']
  ring

end
end Ternary

open OMA.S_oeis_a321839 PowerSeries Ternary

theorem OMA.solution : type_of% @OMA.S_oeis_a321839.main := by
  obtain ⟨c,d,hc,hd⟩ := roots
  have h : (1-2*X : R) ≠ 0 := by
    intro he
    have := congrArg constantCoeff he
    simp at this
  have h16 : (16 : R) ≠ 0 := by
    intro he
    change ((16 : ℕ) : R) = 0 at he
    have hq := congrArg constantCoeff he
    rw [map_natCast, map_zero] at hq
    norm_num at hq
  have ht : (16*X^3*(1-2*X)^2 : R) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h16 (pow_ne_zero _ X_ne_zero)) (pow_ne_zero _ h)
  dsimp only
  rw [origin]
  apply mul_left_cancel₀ ht
  rw [mul_zero, expand_quartic]
  exact quartic hc hd
