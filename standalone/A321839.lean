import Mathlib

/-!
# Smirnov's quartic for the generating function of OEIS A321839

Alois P. Heinz, https://oeis.org/A321839 (ternary words, offset 3).
Mikhail Smirnov, https://oeis.org/A321839/a321839_1.txt (23 November 2026).
Credit: @EugeneDraitsev

The alphabet is ordered by the usual order on Fin 3. Every prefix, including
the word itself, is tested. For lengths below three no word uses all letters.
-/

namespace OMA.S_oeis_a321839

open PowerSeries

/-- Count a letter in the prefix of length t. -/
def pref {n : ℕ} (w : Fin n → Fin 3) (t : ℕ) (i : Fin 3) : ℕ :=
  ∑ j : Fin n, if j.val < t ∧ w j = i then 1 else 0

def ordered (c : Fin 3 → ℕ) : Prop :=
  ∀ i j : Fin 3, i < j → c i = 0 ∨ c j ≤ c i

def good {n : ℕ} (w : Fin n → Fin 3) : Prop :=
  (∀ i, 0 < pref w n i) ∧ ∀ t ≤ n, ordered (pref w t)

noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {w : Fin n → Fin 3 // good w}

noncomputable section

def c4 (x : PowerSeries ℚ) : PowerSeries ℚ :=
  x^5 * (1 - 2*x)^2 * (1 + x)^4 * (1 - x)^8

def c3 (x : PowerSeries ℚ) : PowerSeries ℚ :=
  -2 * x^3 * (1 - 2*x)^2 * (1 + x)^3 * (1 - x)^6 * (1 + x - 5*x^2 + 2*x^3 - 2*x^4 + 3*x^6
    - 2*x^7)

def c2 (x : PowerSeries ℚ) : PowerSeries ℚ :=
  x * (1 - 2*x) * (1 + x)^2 * (1 - x)^4 * (1 + x - 14*x^2 + 4*x^3 + 47*x^4 - 59*x^5 + 56*x^6
    - 101*x^7 + 66*x^8 + 36*x^9 - 113*x^10 + 137*x^11 - 75*x^12 - 34*x^13 + 64*x^14 - 24*x^15)

def c1 (x : PowerSeries ℚ) : PowerSeries ℚ :=
  -(1 + x) * (1 - 2*x) * (1 - x)^2 * (1 + x - 5*x^2 + 2*x^3 - 2*x^4 + 3*x^6 - 2*x^7) * (1 - x
    - 8*x^2 + 10*x^3 + 15*x^4 - 22*x^5 - 35*x^6 + 84*x^7 - 56*x^8 - 29*x^9 + 89*x^10 - 68*x^11
    - 4*x^12 + 36*x^13 - 16*x^14)

def c0 (x : PowerSeries ℚ) : PowerSeries ℚ :=
  x^3 * (6 - 6*x - 79*x^2 + 150*x^3 + 236*x^4 - 880*x^5 + 486*x^6 + 1229*x^7 - 2065*x^8
    - 137*x^9 + 3804*x^10 - 4239*x^11 - 542*x^12 + 6059*x^13 - 6085*x^14 + 456*x^15
    + 4755*x^16 - 4806*x^17 + 1103*x^18 + 1880*x^19 - 1953*x^20 + 512*x^21 + 344*x^22
    - 288*x^23 + 64*x^24)

/-- Smirnov's proposed polynomial identity, as a formal power series over ℚ. -/
def conjecture : Prop :=
    let A : PowerSeries ℚ := PowerSeries.mk fun n => (a n : ℚ)
    c4 X * A^4 + c3 X * A^3 + c2 X * A^2 + c1 X * A + c0 X = 0

end

end OMA.S_oeis_a321839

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

section
open OMA.S_oeis_a321839 PowerSeries Ternary

theorem smirnov_321839 : OMA.S_oeis_a321839.conjecture := by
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
  unfold OMA.S_oeis_a321839.conjecture
  dsimp only
  rw [origin]
  apply mul_left_cancel₀ ht
  rw [mul_zero, expand_quartic]
  exact quartic hc hd

#print axioms smirnov_321839

end

/-! ## Minimal degree over the rational function field
Each of the two squared summands in the radical formula has
a simple zero where the other is a unit. The resulting parity
obstruction rules out every polynomial relation up to degree 3. -/


namespace Ternary.Degree
open Polynomial
noncomputable section

abbrev Pol := Polynomial ℚ
abbrev E : Pol →+* R := Polynomial.coeToPowerSeries.ringHom
lemma inj : Function.Injective E := Polynomial.coe_injective ℚ

lemma simple {a : Pol} {x : ℚ} (h : eval x a = 0) (hd : eval x (derivative a) ≠ 0) :
    rootMultiplicity x a = 1 := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hd
  have hp := (rootMultiplicity_pos ha).mpr (show a.IsRoot x from h)
  have he := rootMultiplicity_sub_one_le_derivative_rootMultiplicity a x
  rw [rootMultiplicity_eq_zero (show ¬(derivative a).IsRoot x from hd)] at he
  omega

-- At a simple zero, the multiplicity on the right would be odd.
lemma parity {p q : Pol} {x : ℚ} (hp : rootMultiplicity x p = 1) (hq : eval x q ≠ 0)
    {a b : Pol} (h : a^2*q = b^2*p) : a = 0 ∧ b = 0 := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  by_cases ha : a = 0
  · simp [ha, hp0] at h
    exact ⟨ha,h⟩
  have hl := mul_ne_zero (pow_ne_zero 2 ha) hq0
  have hr : b^2*p ≠ 0 := h ▸ hl
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hr
  have e := congrArg (rootMultiplicity x) h
  rw [rootMultiplicity_mul hl, rootMultiplicity_mul hr, hp,
    rootMultiplicity_eq_zero (show ¬q.IsRoot x from hq), sq, sq,
    rootMultiplicity_mul (mul_ne_zero ha ha), rootMultiplicity_mul (mul_ne_zero hb hb)] at e
  omega

lemma noSquare {p : Pol} {x : ℚ} (hp : rootMultiplicity x p = 1)
    {a b : Pol} (h : a^2 = b^2*p) : a = 0 ∧ b = 0 :=
  parity hp (q := 1) (by simp) (by simpa using h)

lemma pair {p : Pol} {x : ℚ} (hp : rootMultiplicity x p = 1)
    {u : R} (hu : u^2 = E p) {a b : Pol} (h : E a + E b*u = 0) :
    a = 0 ∧ b = 0 := by
  apply noSquare hp
  apply inj
  rw [map_mul, map_pow, map_pow, ← hu]
  linear_combination (E a - E b*u) * h

lemma triple {p q : Pol} {x y : ℚ} (hp : rootMultiplicity x p = 1)
    (hq : rootMultiplicity y q = 1) (hn : eval x q ≠ 0)
    {u v : R} (hu : u^2 = E p) (hv : v^2 = E q)
    {a b c : Pol} (h : E a + E b*u + E c*v = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h' : E (a^2+b^2*p-c^2*q) + E (2*a*b) * u = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, ← hu, ← hv]
    linear_combination (E a + E b*u - E c*v) * h
  obtain ⟨h1,h2⟩ := pair hp hu h'
  rw [sub_eq_zero] at h1
  simp at h2
  rcases h2 with rfl | rfl
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h1
    obtain ⟨hc,hb⟩ := parity hp hn h1.symm
    exact ⟨rfl,hb,hc⟩
  · simp at h1
    obtain ⟨ha,hc⟩ := noSquare hq h1
    exact ⟨ha,rfl,hc⟩

lemma quad {p q : Pol} {x y : ℚ} (hp : rootMultiplicity x p = 1)
    (hq : rootMultiplicity y q = 1) (hn : eval x q ≠ 0)
    {u v : R} (hu : u^2 = E p) (hv : v^2 = E q)
    {a b c d : Pol} (h : E a + E b*u + E c*v + E d*u*v = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h' : E (a*c-b*d*p) + E (b*c-a*d)*u + E (c^2-d^2*p)*v = 0 := by
    simp only [map_sub, map_mul, map_pow, ← hu]
    linear_combination (E c-E d*u)*h
  obtain ⟨_,_,hcd⟩ := triple hp hq hn hu hv h'
  obtain ⟨rfl,rfl⟩ := noSquare hp (sub_eq_zero.mp hcd)
  simp only [map_zero, zero_mul, add_zero] at h
  obtain ⟨ha,hb⟩ := pair hp hu h
  exact ⟨ha,hb,rfl,rfl⟩

end
end Ternary.Degree

namespace Ternary.Degree
open Polynomial
noncomputable section

lemma cubic {p q : Pol} {x y : ℚ} (hp : rootMultiplicity x p = 1)
    (hq : rootMultiplicity y q = 1) (hn : eval x q ≠ 0)
    {u v : R} (hu : u^2 = E p) (hv : v^2 = E q)
    {a b c d : Pol} (h : E a + E b*(u+v) + E c*(u+v)^2 + E d*(u+v)^3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h' : E (a+c*(p+q)) + E (b+d*(p+3*q))*u + E (b+d*(3*p+q))*v +
      E (2*c)*u*v = 0 := by
    simp only [map_add, map_mul, map_ofNat, ← hu, ← hv]
    linear_combination h
  obtain ⟨ha,hb,hc,hd⟩ := quad hp hq hn hu hv h'
  have hn' : q-p ≠ 0 := by
    intro he
    have hr := rootMultiplicity_eq_zero (show ¬q.IsRoot x from hn)
    rw [sub_eq_zero.mp he, hp] at hr
    contradiction
  have he : 2*d*(q-p) = 0 := by linear_combination hb - hc
  simp [hn'] at he
  simp at hd
  simp [hd] at ha
  simp [he] at hb
  exact ⟨ha,hb,hd,he⟩

lemma translate {p q : Pol} {x y : ℚ} (hp : rootMultiplicity x p = 1)
    (hq : rootMultiplicity y q = 1) (hn : eval x q ≠ 0)
    {u v : R} (hu : u^2 = E p) (hv : v^2 = E q)
    {l t : Pol} (hl : l ≠ 0) {A : R} (hc : E l*A-E t = u+v)
    {a b c d : Pol} (h : E a + E b*A + E c*A^2 + E d*A^3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h' : E (a*l^3+b*l^2*t+c*l*t^2+d*t^3) +
      E (b*l^2+2*c*l*t+3*d*t^2)*(u+v) + E (c*l+3*d*t)*(u+v)^2 + E d*(u+v)^3 = 0 := by
    simp only [map_add, map_mul, map_pow, map_ofNat, ← hc]
    linear_combination E l ^ 3 * h
  obtain ⟨ha,hb,he,hd⟩ := cubic hp hq hn hu hv h'
  simp [hd,hl] at he
  simp [hd,he,hl] at hb
  simp [hd,he,hb,hl] at ha
  exact ⟨ha,hb,he,hd⟩

def scale : Pol := 2*X^2*((1+X)*(1-X)^2)*(1-2*X)
def offset : Pol := (2*X-1)*(2*X^7-3*X^6+2*X^4-2*X^3+5*X^2-X-1)
def left : Pol := (2*X-1)*(2*X^6-2*X^5-X^4+3*X^3-3*X^2+X+1)
def right : Pol := -X*((1+X)*(1-X)^2)*(1+X^2)
def first : Pol := left^2*((1+X)*(1-3*X))
def second : Pol := right^2*((1+2*X)*(1-2*X))

lemma scale_ne : scale ≠ 0 := by
  have h : eval 2 scale ≠ 0 := by norm_num [scale, eval_ofNat]
  intro hz
  simp [hz] at h

lemma first_simple : rootMultiplicity (1/3) first = 1 := by
  apply simple
  · norm_num [first, left, eval_ofNat]
  · have hs : eval (1/3 : ℚ) (1-3*X) = 0 := by norm_num [eval_ofNat]
    rw [first, derivative_mul, derivative_mul, eval_add, eval_mul, eval_mul, hs]
    norm_num [left, eval_ofNat]

lemma second_simple : rootMultiplicity (1/2) second = 1 := by
  apply simple
  · norm_num [second, right, eval_ofNat]
  · have hs : eval (1/2 : ℚ) (1-2*X) = 0 := by norm_num [eval_ofNat]
    rw [second, derivative_mul, derivative_mul, eval_add, eval_mul, eval_mul, hs]
    norm_num [right, eval_ofNat]

lemma separate : eval (1/3 : ℚ) second ≠ 0 := by
  norm_num [second, right, eval_ofNat]

end
end Ternary.Degree

namespace Ternary.Degree
open Polynomial
noncomputable section

lemma mapX : E X = PowerSeries.X := Polynomial.coe_X

/-- The generating series of the words does not satisfy a nontrivial
    polynomial relation of degree at most three over ℚ[X]. Clearing
    denominators gives the same assertion over the rational function field. -/
theorem smirnov_minimal (a b c d : Polynomial ℚ) :
    let A : PowerSeries ℚ := PowerSeries.mk fun n => (OMA.S_oeis_a321839.a n : ℚ)
    (a : PowerSeries ℚ) + (b : PowerSeries ℚ)*A + (c : PowerSeries ℚ)*A^2 +
      (d : PowerSeries ℚ)*A^3 = 0 →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  dsimp only
  rw [origin]
  obtain ⟨r,s,hr,hs⟩ := roots
  let z : R := PowerSeries.X
  have hr' : (1-z-2*z*r)^2 = (1+z)*(1-3*z) := by
    change r = z*(1+r+r^2) at hr
    linear_combination (-4*z)*hr
  have hs' : (1-2*z*s)^2 = (1+2*z)*(1-2*z) := by
    change s = z*(1+s^2) at hs
    linear_combination (-4*z)*hs
  have hu : (Q z*(1-z-2*z*r))^2 = E first := by
    rw [mul_pow, hr']
    simp only [first, left, Q, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, mapX, z]
  have hv : (T z*(1-2*z*s))^2 = E second := by
    rw [mul_pow, hs']
    simp only [second, right, T, K, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat,
      map_neg, mapX, z]
  have hc : E scale*g 0 0 0-E offset = Q z*(1-z-2*z*r)+T z*(1-2*z*s) := by
    simp only [scale, offset, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, mapX]
    exact center hr hs
  intro h
  exact translate first_simple second_simple separate hu hv scale_ne hc h

end
end Ternary.Degree

#print axioms Ternary.Degree.smirnov_minimal


open OMA.S_oeis_a321839

/-- The fourth-degree coefficient in the asserted relation is nonzero. -/
theorem smirnov_leading : c4 PowerSeries.X ≠ 0 := by
  have hd : (1-2*PowerSeries.X : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    simp at this
  have hn : (1-PowerSeries.X : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    simp at this
  unfold c4
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero)
    (pow_ne_zero _ hd)) (pow_ne_zero _ Ternary.oneX)) (pow_ne_zero _ hn)

#print axioms smirnov_leading
