import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card

/-!
# Domination number of the 23-by-23 toroidal queens graph

Source: https://oeis.org/A279402 (A. Zabolotskii, C. M. Mynhardt)
Catalogue: https://lefttosolve.com/p/toroidal-queen-domination-number
Credit: @EugeneDraitsev

Each coordinate lies in ZMod 23. Equality of differences or of sums captures
the two kinds of wrapped diagonal. A queen covers its own square as well.
Different queens may attack one another.
-/

namespace OMA.S_toroidal_queen_domination_number

abbrev Square := ZMod 23 × ZMod 23

def Dominates (D : Finset Square) : Prop :=
  ∀ x y : ZMod 23, ∃ q ∈ D,
    x = q.1 ∨ y = q.2 ∨ x - y = q.1 - q.2 ∨ x + y = q.1 + q.2

/-- Give an attaining placement and rule out every smaller placement. -/
theorem main : (∃ D : Finset Square, D.card = 12 ∧ Dominates D) ∧
    ∀ D : Finset Square, Dominates D → 12 ≤ D.card := by
  sorry

end OMA.S_toroidal_queen_domination_number
