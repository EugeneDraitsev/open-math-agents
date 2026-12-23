import Mathlib

/-!
# Mathar's recurrence for A137644

Source: https://oeis.org/A137644, formula by R. J. Mathar, 11 December 2026.
Paul D. Hanna's sequence starts at n = 0. The recurrence uses four lags.
Credit: @EugeneDraitsev
-/

namespace OMA.S_oeis_a137644

def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), ((n + k).choose k : ℤ) * (n + k).choose (n - k)

/-- The polynomial recurrence for the full range where all five terms are defined. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    45 * (n : ℤ) * (n - 1) * a n
    - 2 * (157 * (n : ℤ) - 66) * (n - 1) * a (n - 1)
    + 12 * (-3 * (n : ℤ)^2 + 21 * n - 26) * a (n - 2)
    - 2 * (14 * (n : ℤ) + 3) * (n - 2) * a (n - 3)
    - 4 * (2 * (n : ℤ) - 5) * (n - 3) * a (n - 4) = 0 := by
  sorry

end OMA.S_oeis_a137644
