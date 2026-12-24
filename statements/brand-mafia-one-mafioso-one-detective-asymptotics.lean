import Mathlib.Topology.Algebra.Ring.Real

/-!
# Mafia with one Mafioso and one Detective

Source: https://lefttosolve.com/p/brand-mafia-one-mafioso-one-detective-asymptotics
M. Brand, How to Defeat a Mafia (of Size 1), §6 and Appendix C, equations (1) and (2).
https://arxiv.org/abs/2611.16496
Credit: @EugeneDraitsev

The parameters are the number v of Villagers and size u of the suspect list.
Natural subtraction in the coefficient u-3 implements max(u-3,0).
Inaccessible states have zero weight in a transition from a valid state.
-/

namespace OMA.S_brand_mafia_one_mafioso_one_detective_asymptotics

open Filter

noncomputable def P0 : ℕ → ℕ → ℝ
  | 0, _ | 1, _ => 1
  | v+2, u =>
    if u ≤ 1 then 0 else
    ((u : ℝ)-1) / u *
      (((u : ℝ)-2) / (v+1 : ℝ) * P0 v (u-2) +
       ((v : ℝ)+3-u) / (v+1 : ℝ) * P0 v (u-1))

noncomputable def P1 : ℕ → ℕ → ℝ
  | 0, _ => 1
  | 1, u | 2, u => if u ≤ 1 then 0 else ((u : ℝ)-1) / u
  | v+3, u =>
    if u ≤ 1 then 0 else
    ((u : ℝ)-1) / u *
      (((u-3 : ℕ) : ℝ) / (v+3 : ℝ) * P1 v.succ (u-3) +
       ((v : ℝ)+4-u) / (v+3 : ℝ) * (((u : ℝ)-2) / ((u : ℝ)-1)) * P1 v.succ (u-2) +
       1 / (v+3 : ℝ) * P0 (v+2) (u-1))

noncomputable def win (n : ℕ) : ℝ := P1 (n-2) (n-1)

theorem main :
    Tendsto (fun m : ℕ => ((2*m+3 : ℕ) : ℝ) * win (2*m+3)) atTop (nhds 1) ∧
    Tendsto (fun m : ℕ => ((2*m+4 : ℕ) : ℝ) * win (2*m+4)) atTop (nhds (3/2)) := by
  sorry

end OMA.S_brand_mafia_one_mafioso_one_detective_asymptotics
