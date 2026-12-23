import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Group.List.Defs

/-!
# Eight successive terms with constant nonzero decimal digit product

Problem P-0128, submitted to Left to Solve by Valentin Strach.
See Bernard Schott's question in OEIS A340907 and the seven-term construction
at https://github.com/ValentinStrach/digit-product-runs .
Credit: @EugeneDraitsev

Decimal digits in Mathlib are listed least significant first. Their order
does not affect the product. Every number evaluated in the question is positive.
-/

namespace OMA.S_is_there_a_run_of_eight_terms_with_the_same_digit_product_un_p_0128

def digitProduct (n : ℕ) : ℕ := (Nat.digits 10 n).prod

/-- The arithmetic progression starts at n and the common difference p is
    also the product of the decimal digits at each of its eight positions. -/
theorem main : ∃ n p : ℕ, 0 < n ∧ 0 < p ∧
    ∀ i : Fin 8, digitProduct (n + i.val * p) = p := by
  sorry

end OMA.S_is_there_a_run_of_eight_terms_with_the_same_digit_product_un_p_0128
