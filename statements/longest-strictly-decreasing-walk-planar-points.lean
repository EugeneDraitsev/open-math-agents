import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Data.Finset.Powerset

/-!
# Can a strictly decreasing planar walk use almost all pairs?

Source: https://lefttosolve.com/p/longest-strictly-decreasing-walk-planar-points
Original walk problem: https://math.stackexchange.com/questions/3514621
Credit: @EugeneDraitsev

The catalogue asks about the asymptotic ratio, following counterexamples
to the linear upper bound suggested in the original question.
Coordinates are real. We compare squared Euclidean distances, since
squaring is strictly increasing on nonnegative reals. Only the first
k+1 points of a walk of length k matter. A repeated vertex is allowed.
-/

namespace OMA.S_longest_strictly_decreasing_walk_planar_points

abbrev Point := ℝ × ℝ

noncomputable def sqDist (p q : Point) : ℝ :=
  (p.1 - q.1)^2 + (p.2 - q.2)^2

def Walk (S : Finset Point) (k : ℕ) (p : ℕ → Point) : Prop :=
  (∀ i, i ≤ k → p i ∈ S) ∧ (∀ i, i < k → p i ≠ p (i+1)) ∧
  ∀ i, i+1 < k → sqDist (p (i+1)) (p (i+2)) < sqDist (p i) (p (i+1))

/-- The maximum length on any n distinct points of the Euclidean plane. -/
noncomputable def L (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (S : Finset Point) (p : ℕ → Point), S.card = n ∧ Walk S k p}

theorem main : Filter.Tendsto (fun n : ℕ => (L n : ℝ) / (n.choose 2 : ℝ))
    Filter.atTop (nhds 1) := by
  sorry

end OMA.S_longest_strictly_decreasing_walk_planar_points
