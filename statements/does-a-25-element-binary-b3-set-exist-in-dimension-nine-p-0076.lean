import Mathlib.Data.Int.Basic
import Mathlib.Logic.Function.Defs

/-!
# A binary B₃ set of 25 words of length nine (P-0076)

Source: https://github.com/mikec-ai/math-research/tree/0e0be6baadc0ee81b1d525f7eae385838140c234/binary-b3
See also OEIS A396704.
Credit: @EugeneDraitsev

An injective enumeration by Fin 25 presents exactly a set of size 25.
The triple of indices may contain repetitions. Coordinates are added in ℤ.
-/

namespace OMA.S_does_a_25_element_binary_b3_set_exist_in_dimension_nine_p_0076

theorem main : ∃ v : Fin 25 → Fin 9 → Fin 2, Function.Injective v ∧
    ∀ a b c d e f : Fin 25,
      (∀ j : Fin 9, ((v a j).val : ℤ) + (v b j).val + (v c j).val =
        ((v d j).val : ℤ) + (v e j).val + (v f j).val) →
      [a, b, c].Perm [d, e, f] := by
  sorry

end OMA.S_does_a_25_element_binary_b3_set_exist_in_dimension_nine_p_0076
