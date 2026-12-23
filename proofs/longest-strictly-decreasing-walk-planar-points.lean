import OMAStatements.S_longest_strictly_decreasing_walk_planar_points
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

-- Problem: longest-strictly-decreasing-walk-planar-points
-- Upstream: https://lefttosolve.com/p/longest-strictly-decreasing-walk-planar-points
-- Credit: @EugeneDraitsev

/-!
Keep points in increasing order of abscissa on the two lines y = 0, 1,
alternating between the lines. Add two points very far to the right,
one per line, with a much smaller horizontal separation. Starting at the
leftmost old point, visit each old point in order, inserting the new
point on the current line before moving to the next old point. Then
follow the old walk. Reflection resets the orientation for induction.
-/

namespace Planar

open OMA.S_longest_strictly_decreasing_walk_planar_points

noncomputable section

lemma flip_dist (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

lemma dist_of_pair {p q a b : Point} (hp : p ≠ q)
    (he : ({p,q} : Finset Point) = {a,b}) : sqDist p q = sqDist a b := by
  have ep : p ∈ ({a,b} : Finset Point) := by rw [←he];simp
  have eq : q ∈ ({a,b} : Finset Point) := by rw [←he];simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at ep eq
  rcases ep with rfl|rfl <;> rcases eq with e|e
  · exact (hp e.symm).elim
  · rw [e]
  · rw [e,flip_dist]
  · exact (hp e.symm).elim

lemma walk_bound {S : Finset Point} {k : ℕ} {p : ℕ → Point} (h : Walk S k p) :
    k ≤ S.card.choose 2 := by
  have dec (i j : ℕ) (hij : i < j) (hj : j < k) :
      sqDist (p j) (p (j+1)) < sqDist (p i) (p (i+1)) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : j=i
      · subst j;exact h.2.2 i hj
      exact lt_trans (h.2.2 j hj) (ih (by omega) (by omega))
  suffices (Finset.range k).card ≤ (S.powersetCard 2).card by simpa using this
  apply Finset.card_le_card_of_injOn (fun i : ℕ => ({p i,p (i+1)} : Finset Point))
  · intro i hi
    have hh := Finset.mem_range.mp hi
    refine Finset.mem_powersetCard.mpr ⟨?_,Finset.card_pair (h.2.1 i hh)⟩
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> exact h.1 _ (by omega)
  · intro i hi j hj he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hd := dist_of_pair (h.2.1 i hi') he
    rcases lt_trichotomy i j with ht|ht|ht
    · exact ((dec _ _ ht hj').ne hd.symm).elim
    · exact ht
    · exact ((dec _ _ ht hi').ne hd).elim

def points (v : ℕ → Point) (m : ℕ) : Finset Point := (Finset.range (m+1)).image v

structure Row (v : ℕ → Point) (m : ℕ) (R : ℝ) : Prop where
  big : 1 ≤ R
  box : ∀ i, i ≤ m → -R ≤ (v i).1 ∧ (v i).1 ≤ R
  line : ∀ i, i ≤ m → (v i).2 = 0 ∨ (v i).2 = 1
  next : ∀ i, i < m → (v (i+1)).2 = 1 - (v i).2
  gap : ∀ i, i < m → 1 ≤ 32*R*((v (i+1)).1-(v i).1)

variable {v : ℕ → Point} {m k : ℕ} {R : ℝ} {S : Finset Point} {p : ℕ → Point}

lemma point_in {i : ℕ} (hi : i ≤ m) : v i ∈ points v m :=
  Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩

lemma Row.count (h : Row v m R) : (points v m).card=m+1 := by
  have step (i : ℕ) (hi : i < m) : (v i).1 < (v (i+1)).1 := by
    by_contra! hle
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 32*R by linarith [h.big])
      (sub_nonpos.mpr hle)
    linarith [h.gap i hi]
  have lt (i j : ℕ) (hij : i < j) (hj : j ≤ m) : (v i).1 < (v j).1 := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases he : j=i
      · subst j;exact step i (by omega)
      exact lt_trans (ih (by omega) (by omega)) (step j (by omega))
  unfold points
  rw [Finset.card_image_iff.mpr,Finset.card_range]
  intro i hi j hj he
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have eq := congrArg Prod.fst he
  rcases lt_trichotomy i j with ht|ht|ht
  · exact ((lt i j ht (by omega)).ne eq).elim
  · exact ht
  · exact ((lt j i ht (by omega)).ne eq.symm).elim

lemma Row.old_edge (h : Row v m R) (a b : Point) (ha : a ∈ points v m)
    (hb : b ∈ points v m) : sqDist a b ≤ 4*R^2+1 := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hj' : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  obtain ⟨ai,bi⟩ := h.box i hi'
  obtain ⟨aj,bj⟩ := h.box j hj'
  have bound : ((v i).1-(v j).1)^2 ≤ 4*R^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2*R-((v i).1-(v j).1) by linarith)
      (show 0 ≤ 2*R+((v i).1-(v j).1) by linarith)]
  unfold sqDist
  rcases h.line i hi' with e|e <;> rcases h.line j hj' with f|f <;> rw [e,f] <;> linarith

def tiny (R : ℝ) : ℝ := 1/(32*(256*R))

lemma tiny_mul (h : 1 ≤ R) : 32*(256*R)*tiny R = 1 := by
  have hp : 0 < R := by linarith
  unfold tiny
  field_simp

lemma tiny_bounds (h : 1 ≤ R) : 0 < tiny R ∧ tiny R ≤ 1 := by
  have hp : 0 < R := by linarith
  unfold tiny
  exact ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 32*(256*R))).mpr (by linarith)⟩

def grow (v : ℕ → Point) (m : ℕ) (R : ℝ) (i : ℕ) : Point :=
  if i ≤ m then v i
  else if i=m+1 then (128*R,1-(v m).2) else (128*R+tiny R,(v m).2)

lemma g_old {i : ℕ} (hi : i ≤ m) : grow v m R i = v i := if_pos hi

lemma g_one : grow v m R (m+1) = (128*R,1-(v m).2) := by simp [grow]

lemma g_two : grow v m R (m+2) = (128*R+tiny R,(v m).2) := by simp [grow]

lemma Row.growRow (h : Row v m R) : Row (grow v m R) (m+2) (256*R) := by
  have hR := h.big
  have ht := tiny_bounds hR
  refine ⟨by linarith,?_,?_,?_,?_⟩
  · intro i hi
    rcases (show i ≤ m ∨ i=m+1 ∨ i=m+2 by omega) with hh|rfl|rfl
    · rw [g_old hh];obtain ⟨a,b⟩ := h.box i hh;constructor <;> linarith
    · rw [g_one];dsimp;constructor <;> linarith
    · rw [g_two];dsimp;constructor <;> linarith
  · intro i hi
    rcases (show i ≤ m ∨ i=m+1 ∨ i=m+2 by omega) with hh|rfl|rfl
    · rw [g_old hh];exact h.line i hh
    · rw [g_one];rcases h.line m le_rfl with e|e <;> norm_num [e]
    · rw [g_two];exact h.line m le_rfl
  · intro i hi
    rcases (show i < m ∨ i=m ∨ i=m+1 by omega) with hh|rfl|rfl
    · rw [g_old (by omega : i+1 ≤ m),g_old hh.le];exact h.next i hh
    · rw [g_one,g_old le_rfl]
    · change (grow v m R (m+2)).2 = 1-(grow v m R (m+1)).2
      rw [g_two,g_one];dsimp;ring
  · intro i hi
    rcases (show i < m ∨ i=m ∨ i=m+1 by omega) with hh|rfl|rfl
    · rw [g_old (by omega : i+1 ≤ m),g_old hh.le]
      linarith [h.gap i hh]
    · rw [g_one,g_old le_rfl]
      dsimp
      nlinarith [mul_nonneg (show 0 ≤ R by linarith)
        (sub_nonneg.mpr (h.box _ le_rfl).2)]
    · change 1 ≤ 32*(256*R)*((grow v m R (m+2)).1-(grow v m R (m+1)).1)
      rw [g_two,g_one];dsimp;rw [add_sub_cancel_left,tiny_mul hR]

lemma grow_contains : points v m ⊆ points (grow v m R) (m+2) := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  have hi' := Finset.mem_range.mp hi
  exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),g_old (by omega)⟩

lemma Row.partner (h : Row v m R) (i : ℕ) (hi : i ≤ m) :
    ∃ a ∈ points (grow v m R) (m+2), a.2=(v i).2 ∧
      (a.1=128*R ∨ a.1=128*R+tiny R) := by
  by_cases e : (v i).2=(v m).2
  · refine ⟨_,point_in le_rfl,?_⟩
    rw [g_two];exact ⟨e.symm,Or.inr rfl⟩
  refine ⟨_,point_in (by omega : m+1 ≤ m+2),?_⟩
  rw [g_one]
  refine ⟨?_,Or.inl rfl⟩
  dsimp
  rcases h.line i hi with a|a <;> rcases h.line m le_rfl with b|b <;> first
    | exact (e (by linarith)).elim
    | linarith

def level (R x : ℝ) : ℝ := (128*R-x)^2+1

lemma horizontal (hr : 1 ≤ R) {x z : ℝ} (hb : -R ≤ x ∧ x ≤ R)
    (hz : z=128*R ∨ z=128*R+tiny R) :
    (128*R-x)^2 ≤ (x-z)^2 ∧ (x-z)^2 < (128*R-x)^2+1 := by
  rcases hz with rfl|rfl
  · constructor <;> linarith
  obtain ⟨hl,hu⟩ := hb
  obtain ⟨ht,ht'⟩ := tiny_bounds hr
  have ha := tiny_mul hr
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ 128*R-x by linarith) ht.le]
  · have hu' := mul_le_mul_of_nonneg_right hl ht.le
    have hc : tiny R^2 ≤ R*tiny R := by nlinarith
    linarith

lemma level_high (h : Row v m R) (i : ℕ) (hi : i ≤ m) :
    4*R^2+1 < level R (v i).1 := by
  have hx := (h.box i hi).2
  have hR := h.big
  unfold level
  nlinarith [mul_nonneg (show 0 ≤ R by linarith) (sub_nonneg.mpr hx)]

lemma level_gap (h : Row v m R) (i : ℕ) (hi : i < m) :
    level R (v (i+1)).1 + 2 < level R (v i).1 := by
  have hx := (h.box i hi.le).2
  have hy := (h.box (i+1) hi).2
  have hr := h.big
  have hk := h.gap i hi
  have hxy : 0 ≤ (v (i+1)).1 - (v i).1 := by
    by_contra! hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 32*R by linarith) hle.le]
  unfold level
  linarith [mul_nonneg hxy (show 0 ≤ 2*R-(v i).1-(v (i+1)).1 by linarith)]

lemma extend_pair (h : Row v m R) (i : ℕ) (hi : i < m) :
    ∃ a ∈ points (grow v m R) (m+2),
      sqDist (v i) a < level R (v i).1 ∧
      sqDist a (v (i+1)) < sqDist (v i) a ∧
      level R (v (i+1)).1 ≤ sqDist a (v (i+1)) := by
  obtain ⟨a,ha,hy,hx⟩ := h.partner i hi.le
  obtain ⟨f,g⟩ := horizontal h.big (h.box i hi.le) hx
  obtain ⟨e,j⟩ := horizontal h.big (h.box (i+1) hi) hx
  have hs : (a.2-(v (i+1)).2)^2=1 := by
    rw [h.next i hi,hy]
    rcases h.line i hi.le with hc|hc <;> norm_num [hc]
  have hg := level_gap h i hi
  unfold level at hg
  refine ⟨a,ha,?_,?_,?_⟩ <;> unfold sqDist
  · rw [hy,sub_self];unfold level;linarith
  · rw [hs,hy,sub_self];linarith
  · rw [hs];unfold level;linarith

def From (S : Finset Point) (k : ℕ) (z : Point) (B : ℝ) : Prop :=
  ∃ p, Walk S k p ∧ p 0=z ∧ (0 < k → sqDist (p 0) (p 1) < B)

def addFront (x : Point) (p : ℕ → Point) : ℕ → Point
  | 0 => x
  | i+1 => p i

lemma different {x y : Point} (h : 0 < sqDist x y) : x ≠ y := by
  rintro rfl
  simp [sqDist] at h

lemma put_before {x y : Point} {B C : ℝ} (w : From S k y B) (hx : x ∈ S)
    (hp : 0 < sqDist x y) (hle : B ≤ sqDist x y) (hlt : sqDist x y < C) :
    From S (k+1) x C := by
  obtain ⟨p,h,rfl,hfirst⟩ := w
  refine ⟨addFront x p,⟨?_,?_,?_⟩,rfl,fun _ => hlt⟩
  · rintro (_|i) hi
    · exact hx
    · exact h.1 i (by omega)
  · rintro (_|i) hi
    · exact different hp
    · exact h.2.1 i (by omega)
  · rintro (_|i) hi
    · exact lt_of_lt_of_le (hfirst (by omega)) hle
    · exact h.2.2 i (by omega)

lemma add_zigzag (h : Row v m R) (hw : Walk (points v m) k p) (hstart : p 0=v m)
    (r : ℕ) (hr : r ≤ m) :
    From (points (grow v m R) (m+2)) (k+2*r) (v (m-r)) (level R (v (m-r)).1) := by
  induction r with
  | zero =>
    simp only [mul_zero,add_zero,Nat.sub_zero]
    refine ⟨p,⟨fun i hi => grow_contains (hw.1 i hi),hw.2⟩,hstart,fun hk => ?_⟩
    exact lt_of_le_of_lt (h.old_edge _ _ (hw.1 _ (by omega)) (hw.1 _ hk)) (level_high h m le_rfl)
  | succ r ih =>
    let i := m-(r+1)
    have hi : i < m := by unfold i;omega
    obtain ⟨a,ha,ha1,ha2,ha3⟩ := extend_pair h i hi
    have old := ih (by omega)
    rw [show m-r=i+1 by unfold i;omega] at old
    have hv := level_high h (i+1) hi
    have hpos : 0 < sqDist a (v (i+1)) := by nlinarith [sq_nonneg R]
    have w := put_before old ha hpos ha3 ha2
    rw [show k+2*(r+1)=k+2*r+1+1 by omega]
    exact put_before w (grow_contains (point_in hi.le)) (lt_trans hpos ha2) le_rfl ha1

def mirror (a : Point) : Point := (-a.1,a.2)

lemma reflect_length (a b : Point) : sqDist (mirror a) (mirror b) = sqDist a b := by
  simp only [sqDist,mirror]
  ring

def turn (v : ℕ → Point) (m i : ℕ) : Point := mirror (v (m-i))

lemma Row.turnRow (h : Row v m R) : Row (turn v m) m R := by
  refine ⟨h.big,?_,?_,?_,?_⟩
  · intro i _
    obtain ⟨hx,hy⟩ := h.box (m-i) (by omega)
    simp only [turn,mirror]
    constructor <;> linarith
  · intro i _;exact h.line (m-i) (by omega)
  · intro i hi
    have e := h.next (m-(i+1)) (by omega)
    rw [show m-(i+1)+1=m-i by omega] at e
    simp only [turn,mirror];linarith
  · intro i hi
    have e := h.gap (m-(i+1)) (by omega)
    rw [show m-(i+1)+1=m-i by omega] at e
    simp only [turn,mirror];linarith

lemma turnWalk (hw : Walk (points v m) k p) :
    Walk (points (turn v m) m) k (fun i => mirror (p i)) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,hje⟩ := Finset.mem_image.mp (hw.1 i hi)
    have hj' := Finset.mem_range.mp hj
    refine Finset.mem_image.mpr ⟨m-j, Finset.mem_range.mpr (by omega),?_⟩
    rw [turn,show m-(m-j)=j by omega,hje]
  · intro i hi he
    apply hw.2.1 i hi
    have ht := congrArg mirror he
    simpa [mirror] using ht
  · intro i hi
    simp only [reflect_length];exact hw.2.2 i hi

def Good (m : ℕ) : Prop :=
  ∃ (R : ℝ) (v : ℕ → Point) (k : ℕ) (p : ℕ → Point),
    Row v m R ∧ Walk (points v m) k p ∧ p 0=v m ∧ k+3*(m/2)=(m+1).choose 2

lemma step (hg : Good m) : Good (m+2) := by
  obtain ⟨R,v,k,p,hr,hw,hs,hk⟩ := hg
  have hc := add_zigzag hr hw hs m le_rfl
  rw [Nat.sub_self] at hc
  obtain ⟨q,hq,hq0,_⟩ := hc
  refine ⟨_,_,_,_,hr.growRow.turnRow,turnWalk hq,?_,?_⟩
  · rw [turn,Nat.sub_self,hq0,g_old (Nat.zero_le m)]
  · have hh (n : ℕ) : (n+1).choose 2=n+n.choose 2 := by
      simpa using Nat.choose_succ_succ n 1
    rw [hh (m+2),hh (m+1)]
    omega

lemma good_zero : Good 0 := by
  let v : ℕ → Point := fun _ => (0,0)
  refine ⟨1,v,0,v,⟨by norm_num,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,rfl,by decide⟩
  · intro i _;norm_num [v]
  · intro i _;exact Or.inl rfl
  · intro i hi;omega
  · intro i hi;omega
  · intro i hi;exact point_in hi
  · intro i hi;omega
  · intro i hi;omega

lemma good_one : Good 1 := by
  let v : ℕ → Point := fun i => (i,i)
  refine ⟨1,v,1,fun i => v (1-i),⟨by norm_num,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,rfl,by decide⟩
  · intro i hi;rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> norm_num [v]
  · intro i hi;rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> norm_num [v]
  · intro i hi;obtain rfl : i=0 := by omega
    norm_num [v]
  · intro i hi;obtain rfl : i=0 := by omega
    norm_num [v]
  · intro i hi;exact point_in (by omega)
  · intro i hi;obtain rfl : i=0 := by omega
    norm_num [v]
  · intro i hi;omega

lemma construct (m : ℕ) : Good m :=
  Nat.twoStepInduction good_zero good_one (fun _ h _ => step h) m

lemma estimates (m : ℕ) :
    L (m+1) ≤ (m+1).choose 2 ∧ (m+1).choose 2 ≤ L (m+1)+3*(m/2) := by
  obtain ⟨R,v,k,p,hr,hw,_,hk⟩ := construct m
  let lengths := {r : ℕ | ∃ (S : Finset Point) (p : ℕ → Point), S.card=m+1 ∧ Walk S r p}
  have hm : k ∈ lengths := ⟨_,_,hr.count,hw⟩
  have hu : ∀ r ∈ lengths, r ≤ (m+1).choose 2 := by
    rintro r ⟨s,w,hs,hh⟩
    rw [← hs]
    exact walk_bound hh
  have hb : BddAbove lengths := ⟨(m+1).choose 2,fun _ => hu _⟩
  have hh : k ≤ L (m+1) := le_csSup hb hm
  exact ⟨csSup_le (show lengths.Nonempty from ⟨k,hm⟩) hu,by omega⟩

lemma twice_pairs (m : ℕ) : 2*(m+1).choose 2=(m+1)*m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h : (m+2).choose 2=m+1+(m+1).choose 2 := by
      simpa using Nat.choose_succ_succ (m+1) 1
    rw [h];nlinarith

theorem ratio : Filter.Tendsto (fun n : ℕ => (L n : ℝ) / (n.choose 2 : ℝ))
    Filter.atTop (nhds 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (3/ε)
  apply Filter.eventually_atTop.mpr
  refine ⟨N+2,?_⟩
  rintro (_|m) hm
  · omega
  have hyp : (N:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast (show N ≤ m+1 by omega)
  have he' := (div_lt_iff₀ he).mp (lt_of_lt_of_le hN hyp)
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨up,lo⟩ := estimates m
  have up' : (L (m+1) : ℝ) ≤ ((m+1).choose 2 : ℝ) := by exact_mod_cast up
  have lo' : 2*((m+1).choose 2 : ℝ) ≤ 2*(L (m+1):ℝ)+3*(m:ℝ) := by
    exact_mod_cast (show 2*(m+1).choose 2 ≤ 2*L (m+1)+3*m by omega)
  have e : 2*((m+1).choose 2 : ℝ) = ((m+1:ℕ):ℝ) * (m:ℝ) := by exact_mod_cast twice_pairs m
  have hc : (0:ℝ) < ((m+1).choose 2 : ℝ) := by
    have hh : (0:ℝ) < ((m+1:ℕ):ℝ)*(m:ℝ) := by positivity
    linarith
  have high := mul_lt_mul_of_pos_right he' hm'
  have small : (L (m+1):ℝ) / ((m+1).choose 2 : ℝ) ≤ 1 :=
    (div_le_iff₀ hc).mpr (by linarith)
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr small)]
  have l : (1-ε)*((m+1).choose 2 : ℝ) < (L (m+1) : ℝ) := by
    linarith [congrArg (fun z : ℝ => z*ε) e]
  linarith [(lt_div_iff₀ hc).mpr l]

end

end Planar

theorem OMA.solution : type_of% @OMA.S_longest_strictly_decreasing_walk_planar_points.main :=
  Planar.ratio
