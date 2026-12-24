import OMAStatements.S_brand_mafia_one_mafioso_one_detective_asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

-- Problem: brand-mafia-one-mafioso-one-detective-asymptotics
-- Upstream: https://lefttosolve.com/p/brand-mafia-one-mafioso-one-detective-asymptotics
-- Credit: @EugeneDraitsev

/-!
Weight each row by the suspect count u and index it by k = v+1-u.
The row without a Detective has an explicit total mass and decreasing
first differences. Two adjacent tails of this row give barriers for
the recurrence with a Detective. Only the leading entry separates them.
-/

namespace BrandMafia

open OMA.S_brand_mafia_one_mafioso_one_detective_asymptotics

open Filter

noncomputable section

def a (v k : ℕ) : ℝ := ((v+1-k : ℕ) : ℝ) * P0 v (v+1-k)
def b (v k : ℕ) : ℝ := ((v+1-k : ℕ) : ℝ) * P1 v (v+1-k)

lemma a_cut {v k : ℕ} (h : v < k) : a v k = 0 := by
  simp [a, Nat.sub_eq_zero_of_le (show v+1 ≤ k by omega)]

lemma b_cut {v k : ℕ} (h : v ≤ k) (hv : 0 < v) : b v k = 0 := by
  rcases h.eq_or_lt with rfl | hl
  · cases v with
    | zero => omega
    | succ v =>
      match v with
      | 0 | 1 | _+2 => simp [b,P1]
  · simp [b, Nat.sub_eq_zero_of_le (show v+1 ≤ k by omega)]

lemma a_first (v : ℕ) :
    (v+1 : ℝ)*a (v+2) 0 = (v+2 : ℝ)*a v 0 := by
  have hn : ¬v+2+1 ≤ 1 := by omega
  simp only [a,Nat.sub_zero,P0,if_neg hn,show v+2+1-2=v+1 by omega]
  push_cast
  field_simp
  ring

lemma a_step (v k : ℕ) :
    (v+1 : ℝ)*a (v+2) (k+1) =
      ((v : ℝ)+1-k)*a v (k+1)+((k : ℝ)+1)*a v k := by
  by_cases hk : k ≤ v
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    have hu : ¬ j+2 ≤ 1 := by omega
    unfold a
    rw [show k+j+2+1-(k+1)=j+2 by omega,show k+j+1-(k+1)=j by omega,
      show k+j+1-k=j+1 by omega, P0, if_neg hu,
      show j+2-2=j by omega,show j+2-1=j+1 by omega]
    push_cast
    field_simp
    ring
  · rw [a_cut (v:=v) (k:=k+1) (by omega),a_cut (v:=v) (k:=k) (by omega)]
    have hu : v+2+1-(k+1) ≤ 1 := by omega
    unfold a
    rw [P0, if_pos hu]
    ring

lemma b_step (v k : ℕ) :
    (v+3 : ℝ)*b (v+3) k =
      ((v : ℝ)+3-k)*b (v+1) (k+1)+(k:ℝ)*b (v+1) k + a (v+2) k := by
  by_cases hk : k ≤ v+1
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk
    have hu : ¬ j+3 ≤ 1 := by omega
    have he : (v : ℝ)+1=(k : ℝ)+j := by exact_mod_cast hj
    unfold b a
    rw [show v+3+1-k=j+3 by omega,show v+1+1-(k+1)=j by omega,
      show v+1+1-k=j+1 by omega, show v+2+1-k=j+2 by omega, P1, if_neg hu,
      show j+3-3=j by omega,show j+3-2=j+1 by omega,show j+3-1=j+2 by omega]
    push_cast
    change ((v:ℝ)+3) * (_ * (_ * (_ * P1 (v+1) _ + _ * P1 (v+1) _ + _ * _))) = _
    rw [show (v:ℝ)+4-((j:ℝ)+3)=(k:ℝ) by linarith,
      show (v:ℝ)+3-k=(j:ℝ)+2 by linarith,
      show (j:ℝ)+3-1=(j:ℝ)+2 by ring]
    field_simp
    ring
  · rw [b_cut (v:=v+1) (k:=k+1) (by omega) (by omega),
      b_cut (v:=v+1) (k:=k) (by omega) (by omega)]
    have h1 : v+2+1-k ≤ 1 := by omega
    by_cases h2 : v+3 ≤ k
    · simp [b_cut h2 (by omega),a,P0,h1]
    have he : k=v+2 := by omega
    subst k
    unfold b a
    rw [show v+3+1-(v+2)=2 by omega,show v+2+1-(v+2)=1 by omega]
    norm_num [P1,P0]

lemma a_support (v k : ℕ) (h : v+1 < 2*k) : a v k=0 := by
  induction v using Nat.twoStepInduction generalizing k with
  | zero | one => exact a_cut (by omega)
  | more v ih _ =>
    cases k with
    | zero => omega
    | succ k =>
      have e := a_step v k
      rw [ih (k+1) (by omega),ih k (by omega)] at e
      exact (mul_eq_zero.mp (show ((v:ℝ)+1)*a (v+2) (k+1)=0 by linarith)).resolve_left
        (by positivity)

def dif (v k : ℕ) : ℝ := a v k - a v (k+1)

lemma dif_zero (v : ℕ) : dif (v+2) 0=dif v 0 := by
  apply mul_left_cancel₀ (show (v:ℝ)+1≠0 by positivity)
  unfold dif
  have e := a_step v 0
  rw [Nat.cast_zero] at e
  linarith [a_first v]

lemma dif_step (v k : ℕ) :
    (v+1 : ℝ)*dif (v+2) (k+1) =
      ((v : ℝ)-k)*dif v (k+1)+((k : ℝ)+1)*dif v k := by
  have e := a_step v (k+1)
  rw [Nat.cast_succ] at e
  unfold dif
  linarith [a_step v k]

lemma dif_cut (v k : ℕ) (h : v<k) : dif v k=0 := by
  unfold dif
  rw [a_cut h, a_cut (v:=v) (k:=k+1) (by omega), sub_self]

lemma row_between (v k : ℕ) (hg : dif v (k+1) ≤ dif v k) :
    dif v (k+1) ≤ dif (v+2) (k+1) ∧ dif (v+2) (k+1) ≤ dif v k := by
  by_cases hk : k ≤ v
  · have hh : (k:ℝ) ≤ v := by exact_mod_cast hk
    constructor <;> apply (mul_le_mul_iff_right₀ (by positivity : 0 < (v:ℝ)+1)).mp <;>
      rw [dif_step]
    · linarith [mul_nonneg (by positivity : 0 ≤ (k:ℝ)+1) (sub_nonneg.mpr hg)]
    · linarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hg)]
  have he : dif (v+2) (k+1)=0 := by
    unfold dif
    rw [a_support _ _ (by omega),a_support _ _ (by omega),sub_self]
  rw [he,dif_cut v k (by omega),dif_cut v (k+1) (by omega)]
  exact ⟨le_rfl,le_rfl⟩

lemma shape (v k : ℕ) : 0 ≤ dif v k ∧ dif v (k+1) ≤ dif v k := by
  induction v using Nat.twoStepInduction generalizing k with
  | zero =>
    cases k with
    | zero => norm_num [dif,a,P0]
    | succ k =>
      rw [dif_cut 0 (k+1) (by omega),dif_cut 0 (k+1+1) (by omega)]
      exact ⟨le_rfl,le_rfl⟩
  | one =>
    by_cases hk : k ≤ 1
    · interval_cases k <;> norm_num [dif,a,P0]
    rw [dif_cut 1 k (by omega),dif_cut 1 (k+1) (by omega)]
    exact ⟨le_rfl,le_rfl⟩
  | more v ih _ =>
    have t := (row_between v k (ih k).2).2
    have l : dif v k ≤ dif (v+2) k := by
      cases k with
      | zero => rw [dif_zero]
      | succ k => exact (row_between v k (ih k).2).1
    exact ⟨le_trans (ih k).1 l, le_trans t l⟩

lemma gap_est (v k : ℕ) :
    2*a v k ≤ ((v:ℝ)+3-2*k)*dif v k := by
  suffices hh : ∀ n k : ℕ, v+1 < 2*(k+n) →
      2*a v k ≤ ((v:ℝ)+3-2*k)*dif v k from hh (v+1) k (by omega)
  intro n
  induction n with
  | zero =>
    intro i hi
    unfold dif
    rw [a_support v i (by omega),a_support v (i+1) (by omega)]
    simp
  | succ n ih =>
    intro i hi
    by_cases h : v+1 < 2*i
    · unfold dif
      rw [a_support v i h,a_support v (i+1) (by omega)]
      simp
    have h' : (0:ℝ) ≤ (v:ℝ)+1-2*i := sub_nonneg.mpr (by exact_mod_cast (not_lt.mp h))
    have hj := ih (i+1) (by omega)
    rw [Nat.cast_succ] at hj
    have he := mul_le_mul_of_nonneg_left (shape v i).2 h'
    have hdiff : dif v i = a v i - a v (i+1) := rfl
    linarith

def mass (v : ℕ) : ℝ := if v%2 = 0 then 1 else 3/2

/-- Subtract the first k entries from the predicted total.
The identities below show this is exactly the remaining tail. -/
def tail (v : ℕ) : ℕ → ℝ
  | 0 => ((v:ℝ)+1)*mass v
  | k+1 => tail v k - a v k

lemma tail_zero (v : ℕ) :
    (v+1 : ℝ)*tail (v+2) 0=(v+3 : ℝ)*tail v 0 := by
  have hm : mass (v+2)=mass v := by
    unfold mass
    rw [show (v+2)%2=v%2 by omega]
  rw [tail,tail,hm]
  push_cast
  ring

lemma tail_step (v k : ℕ) :
    (v+1 : ℝ)*tail (v+2) k =
      (v+3 : ℝ)*tail v k + (k:ℝ)*a v (k-1) := by
  induction k with
  | zero => simpa only [Nat.cast_zero,zero_mul,add_zero] using tail_zero v
  | succ k ih =>
    rw [tail,tail,Nat.add_sub_cancel,Nat.cast_succ]
    cases k with
    | zero =>
      rw [Nat.cast_zero] at ih ⊢
      linarith [a_first v]
    | succ k =>
      rw [Nat.add_sub_cancel,Nat.cast_succ] at ih
      rw [Nat.cast_succ]
      linarith [a_step v k]

lemma tail_cut (v k : ℕ) (hk : v < k) : tail v k=0 := by
  have small (w : ℕ) (hw : w≤1) (i : ℕ) (hi : w<i) : tail w i=0 := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases hl : w < i
      · rw [tail,ih hl,a_cut hl,sub_self]
      have he : i=w := by omega
      subst i
      interval_cases w <;> norm_num [tail,mass,a,P0]
  induction v using Nat.twoStepInduction generalizing k with
  | zero | one => exact small _ (by decide) k hk
  | more v ih _ =>
    have e := tail_step v k
    rw [ih k (by omega),a_cut (v:=v) (k:=k-1) (by omega)] at e
    exact (mul_eq_zero.mp (show ((v:ℝ)+1)*tail (v+2) k=0 by linarith)).resolve_left
      (by positivity)

lemma a_nonneg (v k : ℕ) : 0 ≤ a v k := by
  suffices hh : ∀ n k : ℕ, v < k+n → 0 ≤ a v k from hh (v+1) k (by omega)
  intro n
  induction n with
  | zero =>
    intro i hi
    rw [a_cut (by omega : v < i)]
  | succ n ih =>
    intro i hi
    have := (shape v i).1
    unfold dif at this
    linarith [ih (i+1) (by omega)]

lemma up_cost (v k : ℕ) :
    0 ≤ (k:ℝ)*(((v:ℝ)+3)*a (v+2) (k-1)-((v:ℝ)+5)*a (v+2) k) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel]
    apply mul_nonneg (by positivity)
    have h := gap_est (v+2) (k+1)
    have e := (shape (v+2) k).2
    push_cast at h
    have b := mul_nonneg (show (0:ℝ) ≤ k by positivity) (shape (v+2) (k+1)).1
    have c := mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ (v:ℝ)+3 by positivity)
    have he : dif (v+2) k = a (v+2) k-a (v+2) (k+1) := rfl
    rw [he] at c
    linarith

lemma low_cost (v k : ℕ) :
    0 ≤ ((v:ℝ)+3)*((v:ℝ)+4-k)*a (v+2) k -
      ((v:ℝ)+5)*((v:ℝ)+3-k)*a (v+2) (k+1) := by
  have h := gap_est (v+2) k
  push_cast at h
  have d := (shape (v+2) k).1
  have e : a (v+2) k ≤ ((v:ℝ)+3-k)*dif (v+2) k := by
    linarith [mul_nonneg (by positivity : 0 ≤ (v:ℝ)+1) d]
  have b := mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ (v:ℝ)+5 by positivity)
  unfold dif at b
  linarith [mul_nonneg (by positivity : 0 ≤ (k:ℝ)+1) (a_nonneg (v+2) k)]

def Between (v k : ℕ) : Prop :=
  tail (v+1) (k+1) ≤ ((v:ℝ)+2)*b v k ∧ ((v:ℝ)+2)*b v k ≤ tail (v+1) k

lemma initial3 (k : ℕ) : Between 3 k := by
  by_cases hk : k ≤ 4
  · interval_cases k <;> norm_num [Between,tail,mass,a,b,P1,P0]
  unfold Between
  rw [b_cut (by omega : 3≤k) (by decide),tail_cut _ _ (by omega),tail_cut _ _ (by omega)]
  simp

lemma initial4 (k : ℕ) (hk0 : k≠0) : Between 4 k := by
  by_cases hk : k ≤ 5
  · interval_cases k <;> first | omega | norm_num [Between,tail,mass,a,b,P1,P0]
  unfold Between
  rw [b_cut (by omega : 4≤k) (by decide),tail_cut _ _ (by omega),tail_cut _ _ (by omega)]
  simp

lemma between_step (v k : ℕ) (h0 : k ≠ 0 → Between (v+1) k)
    (h1 : Between (v+1) (k+1)) : Between (v+3) k := by
  by_cases hk : v+3 < k
  · have htail : tail (v+3+1) k=0 := by
      have e := tail_step (v+2) k
      rw [tail_cut (v+2) k (by omega),a_cut (v:=v+2) (k:=k-1) (by omega)] at e
      exact (mul_eq_zero.mp (show (((v+2:ℕ):ℝ)+1)*tail (v+2+2) k=0 by linarith)).resolve_left
        (by positivity)
    unfold Between
    rw [b_cut (le_of_lt hk) (by omega),htail,tail_cut _ _ (by omega)]
    simp
  have hc : 0 ≤ (v:ℝ)+3-k := sub_nonneg.mpr (by exact_mod_cast not_lt.mp hk)
  have hc' : 0 ≤ ((v:ℝ)+5)*((v:ℝ)+3-k) := mul_nonneg (by positivity) hc
  have hz : (k:ℝ) * tail (v+2) (k+1) ≤ (k:ℝ) * (((v:ℝ)+3)*b (v+1) k) ∧
      (k:ℝ)*(((v:ℝ)+3)*b (v+1) k) ≤ (k:ℝ)*tail (v+2) k := by
    by_cases h : k=0
    · simp [h]
    obtain ⟨hl,hu⟩ := h0 h
    rw [Nat.cast_add_one,show (v:ℝ)+1+2=(v:ℝ)+3 by ring] at hl hu
    exact ⟨mul_le_mul_of_nonneg_left hl (by positivity),
      mul_le_mul_of_nonneg_left hu (by positivity)⟩
  obtain ⟨hl,hu⟩ := h1
  rw [Nat.cast_add_one,show (v:ℝ)+1+2=(v:ℝ)+3 by ring] at hl hu
  have hp := mul_le_mul_of_nonneg_left hz.1 (show 0 ≤ (v:ℝ)+5 by positivity)
  have hq := mul_le_mul_of_nonneg_left hz.2 (show 0 ≤ (v:ℝ)+5 by positivity)
  have hl' := mul_le_mul_of_nonneg_left hl hc'
  have hu' := mul_le_mul_of_nonneg_left hu hc'
  have eb := congrArg (fun z : ℝ => ((v:ℝ)+3)*((v:ℝ)+5)*z) (b_step v k)
  have et := congrArg (fun z : ℝ => ((v:ℝ)+3)*z) (tail_step (v+2) k)
  have es := congrArg (fun z : ℝ => ((v:ℝ)+3)*z) (tail_step (v+2) (k+1))
  rw [Nat.add_sub_cancel] at es
  push_cast at et es
  rw [show v+1+1=v+2 by omega] at hl' hu'
  rw [tail] at hl' hu'
  unfold Between
  push_cast
  constructor <;> apply (mul_le_mul_iff_right₀ (by positivity : 0 < ((v:ℝ)+3)^2)).mp
  · linarith only [hp,hl',eb,es,low_cost v k]
  · linarith only [hq,hu',eb,et,up_cost v k]

lemma barrier (n k : ℕ) (hn : n+3=4 → k≠0) : Between (n+3) k := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => exact initial3 k
  | one => exact initial4 k (hn rfl)
  | more n ih _ =>
    exact between_step (n+2) k (fun h => ih k (fun _ => h)) (ih (k+1) (by omega))

lemma leading (v : ℕ) : a v 0 ^ 2 ≤ 4*v+2 := by
  induction v using Nat.twoStepInduction with
  | zero | one => norm_num [a,P0]
  | more v ih _ =>
    have h := mul_le_mul_of_nonneg_left ih (sq_nonneg ((v:ℝ)+2))
    have e := congrArg (fun z : ℝ => z^2) (a_first v)
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < ((v:ℝ)+1)^2)).mp
    push_cast
    linarith

lemma accuracy (v : ℕ) (hv : 5 ≤ v) (ε : ℝ) (he : 0 < ε)
    (hbig : 6 < ε^2*((v:ℝ)+1)) :
    dist (((v+2:ℕ):ℝ)*win (v+2)) (mass (v+1)) < ε := by
  have hb : Between v 0 := by
    have := barrier (v-3) 0 (by omega)
    rw [Nat.sub_add_cancel (by omega : 3 ≤ v)] at this
    exact this
  have hr : 4*((v:ℝ)+1)+2 < (ε*((v:ℝ)+1))^2 := by
    have t := mul_lt_mul_of_pos_right hbig (by positivity : 0 < (v:ℝ)+1)
    linarith [show (0:ℝ) ≤ v by positivity]
  have hl := leading (v+1)
  push_cast at hl
  have hpos : 0 < ε*((v:ℝ)+1) := by positivity
  have hlo : a (v+1) 0 < ε*((v:ℝ)+1) := by
    by_contra! h
    linarith [pow_le_pow_left₀ hpos.le h 2]
  have hm : 0 ≤ mass (v+1) ∧ mass (v+1) < ε*((v:ℝ)+1) := by
    have h : 0 ≤ mass (v+1) ∧ mass (v+1) ≤ 2 := by
      unfold mass
      split <;> norm_num
    have ht : 2 < ε*((v:ℝ)+1) := by
      by_contra! he'
      linarith [pow_le_pow_left₀ hpos.le he' 2,show (0:ℝ) ≤ v by positivity]
    exact ⟨h.1,lt_of_le_of_lt h.2 ht⟩
  have hw : b v 0=((v:ℝ)+1)*win (v+2) := by
    simp [b,win]
  unfold Between at hb
  rw [hw,tail,tail,tail] at hb
  push_cast at hb
  rw [Real.dist_eq,abs_lt]
  push_cast
  constructor <;> apply (mul_lt_mul_iff_right₀ (by positivity : 0 < (v:ℝ)+1)).mp <;>
    linarith [hb.1,hb.2,hm.1,hm.2]

theorem odd_limit :
    Tendsto (fun m : ℕ => ((2*m+3 : ℕ) : ℝ) * win (2*m+3)) atTop (nhds 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (6/ε^2)
  apply eventually_atTop.mpr
  refine ⟨N+2,fun m hm => ?_⟩
  have h : (N:ℝ) ≤ ((2*m+1:ℕ):ℝ)+1 := by exact_mod_cast (show N≤2*m+1+1 by omega)
  have he' := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp (lt_of_lt_of_le hN h)
  have a := accuracy (2*m+1) (by omega) ε he (by linarith)
  rw [show mass (2*m+1+1)=1 by simp [mass,show (2*m+1+1)%2=0 by omega]] at a
  exact a

theorem even_limit :
    Tendsto (fun m : ℕ => ((2*m+4 : ℕ) : ℝ) * win (2*m+4)) atTop (nhds (3/2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (6/ε^2)
  apply eventually_atTop.mpr
  refine ⟨N+2,fun m hm => ?_⟩
  have h : (N:ℝ) ≤ ((2*m+2:ℕ):ℝ)+1 := by exact_mod_cast (show N≤2*m+2+1 by omega)
  have he' := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp (lt_of_lt_of_le hN h)
  have a := accuracy (2*m+2) (by omega) ε he (by linarith)
  rw [show mass (2*m+2+1)=3/2 by simp [mass,show (2*m+2+1)%2=1 by omega]] at a
  exact a

end

end BrandMafia

theorem OMA.solution : type_of% @OMA.S_brand_mafia_one_mafioso_one_detective_asymptotics.main :=
  ⟨BrandMafia.odd_limit, BrandMafia.even_limit⟩
