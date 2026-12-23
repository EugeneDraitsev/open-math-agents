import Mathlib

/-!
# Mathar's recurrence for A137637

Source: https://oeis.org/A137637, formula by R. J. Mathar, 11 December 2026.
Paul D. Hanna's sequence starts at n = 0. The recurrence uses five lags.
Credit: @EugeneDraitsev
-/

namespace OMA.S_oeis_a137637

def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), ((2*k + 2).choose k : ℤ) * (2*k + 2).choose (n - k)

/-- The polynomial recurrence for the full range where all six terms are defined. -/
theorem main : ∀ n : ℕ, 5 ≤ n →
    -((n : ℤ) + 2) * (73 * n - 24) * a n
    + 2 * (70 * (n : ℤ)^2 + 184 * n + 211) * a (n - 1)
    + (1113 * (n : ℤ)^2 + 126 * n + 604) * a (n - 2)
    + 4 * (456 * (n : ℤ)^2 - 525 * n + 122) * a (n - 3)
    + 4 * (310 * (n : ℤ)^2 - 696 * n + 291) * a (n - 4)
    + 2 * (79 * (n : ℤ) - 63) * (2 * n - 5) * a (n - 5) = 0 := by
  sorry

end OMA.S_oeis_a137637
