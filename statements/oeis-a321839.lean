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
theorem main :
    let A : PowerSeries ℚ := PowerSeries.mk fun n => (a n : ℚ)
    c4 X * A^4 + c3 X * A^3 + c2 X * A^2 + c1 X * A + c0 X = 0 := by
  sorry

end

end OMA.S_oeis_a321839
