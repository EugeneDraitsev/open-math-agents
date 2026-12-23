import Mathlib.NumberTheory.Divisors

/-!
# An alternating divisor convolution at powers of two

Bipul Kumar Sarmah and Gitartha Kalita, Conjecture 6.12.
Source: https://arxiv.org/html/2612.14686v1#S6.Thmconjecture1
Credit: @EugeneDraitsev

The coefficient c is defined immediately before equation (6.2).
-/

namespace OMA.S_arxiv_2612_14686_conj_6_12

def coeff (N : ℕ) : ℤ :=
  ∑ k ∈ (Finset.range N).filter (fun k => 0 < k ∧ k ^ 2 < N),
    (-1 : ℤ) ^ k * ((N - k ^ 2).divisors.card : ℤ)

theorem main : ∀ n : ℕ, 2 ≤ n →
    coeff (2 ^ n) % 4 = if n % 4 = 0 then 0 else if n % 4 = 2 then 2 else 1 := by
  sorry

end OMA.S_arxiv_2612_14686_conj_6_12
