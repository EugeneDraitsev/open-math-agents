import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H2.R1.H1.R1.H1.R1
-- Credit: @EugeneDraitsev
-- H2 := ∀ {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C),     T.Reconstructed → T.OperatorProductExpansion →     (∀ (n : ℕ) (a : Fin n → T.Tag),       (∃ f : Fin n → TestFunction, (∀ i, HasCompactSupport (f i : Spacetime → ℂ)) ∧         T.theory.fields.vacuumExpectation (fun i => T.toLabel (a i).1 (a i).2) f ≠ 0) →       ∃ (h : Fin n → ℝ) (b : ℝ), StrictMono h ∧ 0 < b ∧         ContinuousOn (fun z : ℂ × Hierarchy.OPEPoints n =>           T.continuation a (fun i => (time (z.2.ofLp i) : ℂ) + (h i : ℂ) * z.1)             (Hierarchy.spatialPoints z.2))           ({z : ℂ | 0 < z.im ∧ z.im < b} ×ˢ Set.univ)) →     (∀ q l, T.theory.poincare.onLabels (T.theory.poincare.pureTranslation q) l = l)

/-!
# Rigidity of the translation action on field labels

We use the exact strip hypothesis in the step, for products whose vacuum
expectation is nonzero on at least one compact tensor. We do not assume that
the unsmeared continuation is covariant, nor any bounds at the real boundary.

* Weak local cyclicity via bounded spectral half-plane functions, then
  separation. The vacuum vectors distinguish the labels. Baire, finite
  grades and boosts make the action on the first spatial axis unipotent
  on each label.
* A nontrivial translation would give a length-two Jordan chain. Form
  arbitrarily long words by adjoining the reflected word repeatedly.
  Their top finite differences are nonzero already on small supports.
* The boundary values determine the continuation. A vertical uniqueness
  argument uses Baire and horizontal averaging. Thus the finite difference
  identities for translated tests transfer to the Euclidean functions.
* The degree-zero OPE with no spectators bounds the translated correlations
  at small separated configurations by a fixed finite set of channels.
  The difference must vanish there for words longer than the channel order.
  Analytic continuation and the boundary limit contradict the local tests.
  Rotations and a boost give all remaining directions.

This result does not assume or establish a lower mass gap.
-/

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal
namespace YMScaling

abbrev Index (n : ℕ) := Σ _ : Fin n, Axis

/-- Flattened real coordinates respect the normalizations of both Euclidean volumes. -/
def pack (n : ℕ) : (Index n → ℝ) ≃ᵐ Points n :=
  (MeasurableEquiv.toLp 2 (Index n → ℝ)).trans
    (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Axis) => ℝ)).toMeasurableEquiv

theorem pack_preserves (n : ℕ) : MeasurePreserving (pack n) volume volume :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Axis) => ℝ)).measurePreserving.comp
    (PiLp.volume_preserving_toLp (Index n))

theorem pack_continuous (n : ℕ) : Continuous (pack n) :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Axis) => ℝ)).continuous.comp
    (PiLp.homeomorph 2 (fun _ : Index n => ℝ)).symm.continuous

theorem pack_coord {n : ℕ} (u : Index n → ℝ) (i : Fin n) (a : Axis) :
    pack n u i a = u ⟨i,a⟩ := rfl

/-- The measure on configurations, read as the usual product of spacetime measures. -/
theorem tuple_preserves (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → Spacetime)) volume volume := by
  let e := (MeasurableEquiv.toLp 2 (Fin n → Spacetime)).trans (pack n).symm
  have he : MeasurePreserving e volume volume := by
    refine ⟨e.measurable, Eq.symm (Measure.pi_eq (μ := fun _ : Index n => (volume : Measure ℝ)) ?_)⟩
    intro s hs
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    let t := fun i : Fin n => univ.pi (fun a : Axis => s ⟨i,a⟩)
    have hpre : e ⁻¹' univ.pi s =
        univ.pi (fun i => (WithLp.ofLp : Spacetime → Axis → ℝ) ⁻¹' t i) := by
      ext w
      simp only [mem_preimage, mem_univ_pi, t]
      exact ⟨fun h i a => h ⟨i,a⟩, fun h j => h j.1 j.2⟩
    rw [hpre, volume_pi_pi, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [(PiLp.volume_preserving_ofLp Axis).measure_preimage
      (MeasurableSet.univ_pi (fun a => hs ⟨i,a⟩)).nullMeasurableSet, volume_pi_pi]
  exact ((he.trans (pack_preserves n)) : MeasurePreserving (e.trans (pack n)) volume volume)

theorem tensor_integral {n : ℕ} (f : Fin n → YangMills.TestFunction) :
    (∫ x, Hierarchy.tensorTest f x) = ∏ i, ∫ z : Spacetime, f i z := by
  rw [← (tuple_preserves n).integral_comp' (Hierarchy.tensorTest f)]
  exact integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure Spacetime))
    (fun i => (f i : Spacetime → ℂ))

end YMScaling
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : Y → ℂ → ℂ)

/-- Derivatives of the time continuation, read on the Euclidean slice. -/
lemma smooth_slice_derivatives (ha : ∀ y, Differentiable ℂ (F y))
    (hf : ContDiff ℝ ∞ (fun p : Y × ℝ => F p.1 p.2)) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : Y × ℝ => iteratedDeriv n (F p.1) (p.2:ℂ)) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih =>
    let G := fun (y : Y) (t : ℝ) => iteratedDeriv n (F y) (t:ℂ)
    have hG : ContDiff ℝ ∞ (uncurry G) := ih
    have hG' : ContDiff ℝ ∞ (uncurry (fun (p : Y × ℝ) => G p.1)) :=
      hG.comp ((contDiff_fst.fst).prodMk contDiff_snd)
    have H : ContDiff ℝ ∞ (fun p : Y × ℝ => (fderiv ℝ (G p.1) p.2) 1) :=
      hG'.fderiv_apply contDiff_snd contDiff_const (by simp)
    convert! H using 1
    ext1 p
    have hd : Differentiable ℂ (iteratedDeriv n (F p.1)) :=
      ContDiff.differentiable_iteratedDeriv' n ((ha _).contDiff)
    rw [iteratedDeriv_succ]
    exact ((hd (p.2:ℂ)).hasDerivAt.comp_ofReal.deriv).symm

def coef (n : ℕ) (y : Y) : ℂ := (n.factorial:ℂ)⁻¹ * iteratedDeriv n (F y) 0

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
lemma series_value (ha : ∀ y, Differentiable ℂ (F y)) (y : Y) (z : ℂ) :
    HasSum (fun n => coef F n y * z^n) (F y z) := by
  have h := Complex.hasSum_taylorSeries_of_entire (ha y) 0 z
  suffices (fun n => coef F n y * z^n) =
      fun n : ℕ => (n.factorial:ℂ)⁻¹ • (z-0)^n • iteratedDeriv n (F y) 0 by
    rw [this]; exact h
  funext n
  simp only [coef, smul_eq_mul, sub_zero]
  ring

/-- Smoothness only on the Euclidean slice and entire continuation in one time
variable imply joint continuity on open spatial patches, dense for any fixed
finite time window. No uniform growth assumption on the continued family. -/
theorem patch [CompleteSpace Y] (ha : ∀ y, Differentiable ℂ (F y))
    (hf : ContDiff ℝ ∞ (fun p : Y × ℝ => F p.1 p.2)) {R : ℝ} (hR : 0 < R) :
    ∃ G : Set Y, IsOpen G ∧ Dense G ∧ ∀ y ∈ G, ∀ z : ℂ, ‖z‖ < R →
      ContinuousAt (uncurry F) (y,z) := by
  have hc : ∀ n : ℕ, Continuous (coef F n) := by
    intro n
    have h := (smooth_slice_derivatives F ha hf n).continuous.comp
      (continuous_id.prodMk (continuous_const (y := (0:ℝ))))
    apply continuous_const.mul (f := fun _ => (n.factorial:ℂ)⁻¹)
    simpa [Function.comp_def] using h
  let S := fun k : ℕ => {y : Y | ∀ n, ‖coef F n y‖ * (2*R)^n ≤ (k:ℝ)}
  have hclosed (k : ℕ) : IsClosed (S k) := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun n => isClosed_le ((hc n).norm.mul continuous_const) continuous_const
  have hcover : ⋃ k, S k = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨B,hB⟩ := (series_value F ha y ((2*R:ℝ):ℂ)).summable.tendsto_atTop_zero.norm.bddAbove_range
    obtain ⟨k,hk⟩ := exists_nat_gt B
    refine mem_iUnion.mpr ⟨k,fun n => ?_⟩
    have hn := (hB (mem_range_self n)).trans hk.le
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR, abs_of_pos (by norm_num : (0:ℝ) < 2)] using hn
  refine ⟨⋃ k, interior (S k), isOpen_iUnion (fun _ => isOpen_interior),
    dense_iUnion_interior_of_closed hclosed hcover, ?_⟩
  intro y hy z hz
  obtain ⟨k,hk⟩ := mem_iUnion.mp hy
  let Z := {w : ℂ | ‖w‖ < R}
  have hz' : Z ∈ 𝓝 z := (isOpen_lt continuous_norm continuous_const).mem_nhds hz
  have hloc : S k ×ˢ Z ∈ 𝓝 (y,z) :=
    prod_mem_nhds (mem_interior_iff_mem_nhds.mp hk) hz'
  let term := fun (n : ℕ) (p : Y × ℂ) => coef F n p.1 * p.2^n
  have hb : ∀ n : ℕ, ∀ p ∈ S k ×ˢ Z, ‖term n p‖ ≤ (k:ℝ) * (1/2:ℝ)^n := by
    intro n p hp
    unfold term
    rw [norm_mul, norm_pow]
    calc
      _ ≤ ‖coef F n p.1‖ * R ^ n := by
        gcongr; exact (show ‖p.2‖ < R from hp.2).le
      _ = (‖coef F n p.1‖ * (2 * R) ^ n) * (1/2:ℝ) ^ n := by
        rw [mul_assoc, ← mul_pow, show 2 * R * (1/2) = R by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hp.1 n) (by positivity)
  have he : uncurry F = fun p => ∑' n, term n p :=
    funext fun p => (series_value F ha p.1 p.2).tsum_eq.symm
  rw [he]
  refine (continuousOn_tsum (f := term) ?_ ?_ hb).continuousAt hloc
  · intro n
    exact (((hc n).comp continuous_fst).mul (continuous_snd.pow n)).continuousOn
  · exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _
end

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness
open scoped Convolution

def bump (n : ℕ) : ContDiffBump (0:Spacetime) :=
  ⟨(1/((n:ℝ)+1))/2,1/((n:ℝ)+1),by positivity, half_lt_self (by positivity)⟩

def spot (x : Spacetime) (n : ℕ) : YangMills.TestFunction :=
  SchwartzMap.postcompCLM Complex.ofRealCLM
    (((bump n).hasCompactSupport_normed (μ := volume)).comp_homeomorph
      (Homeomorph.subLeft x) |>.toSchwartzMap
        ((bump n).contDiff_normed.comp (contDiff_const.sub contDiff_id)))

/-- The same normalized, compactly supported test family recovers every
measurable scalar kernel at each of its continuity points. -/
lemma spot_limit {f : Spacetime → ℂ} {x : Spacetime} (hm : Measurable f)
    (hc : ContinuousAt f x) :
    Tendsto (fun n => ∫ y, f y * spot x n y) atTop (𝓝 (f x)) := by
  have hb : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h := ContDiffBump.convolution_tendsto_right (g := fun _ => f) (μ := volume)
    hb (Eventually.of_forall fun _ => hm.aestronglyMeasurable)
    ((show Tendsto f (𝓝 x) (𝓝 (f x)) from hc).comp tendsto_snd)
    (tendsto_const_nhds (x := x))
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [convolution_def, ← integral_sub_left_eq_self (fun y => f y * spot x n y) volume x]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change (bump n).normed volume y • f (x-y) =
    f (x-y) * (((bump n).normed volume (x-(x-y)) : ℝ) : ℂ)
  rw [sub_sub_cancel, Complex.real_smul, mul_comm]

lemma extend_time {A B : ℂ → ℂ} (ha : Differentiable ℂ A) (hb : Differentiable ℂ B)
    (h : ∀ t : ℝ, |t| < 1 → A (-(t:ℂ)*Complex.I) = B (-(t:ℂ)*Complex.I)) :
    A = B := by
  have ht : Tendsto (fun t : ℝ => -(t:ℂ)*Complex.I) (𝓝[>] 0) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hcont : Continuous fun t : ℝ => -(t:ℂ)*Complex.I := by fun_prop
      simpa only [Complex.ofReal_zero, neg_zero, zero_mul] using
        (hcont.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t hpos
      exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
        (ne_of_gt (show 0 < t from hpos)))) Complex.I_ne_zero
  have he : ∃ᶠ z in 𝓝[≠] (0:ℂ), A z = B z := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds
      (by norm_num : (-1:ℝ) < 0) (zero_lt_one : (0:ℝ)<1))] with t ht'
    exact h t (abs_lt.mpr ht')
  have HA : AnalyticOnNhd ℂ A univ := fun z _ => ha.analyticAt z
  have HB : AnalyticOnNhd ℂ B univ := fun z _ => hb.analyticAt z
  exact funext fun z => HA.eqOn_of_preconnected_of_frequently_eq HB
    isPreconnected_univ (mem_univ 0) he (mem_univ z)

lemma measurable_trace {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (F : Y → ℂ → ℂ) (ha : ∀ y, Differentiable ℂ (F y))
    (hf : ContDiff ℝ ∞ (fun p : Y × ℝ => F p.1 p.2))
    (a : Spacetime → Y) (b : Spacetime → ℂ) (h1 : Continuous a) (h2 : Continuous b) :
    Measurable (fun x => F (a x) (b x)) := by
  have he : (fun x => F (a x) (b x)) =
      fun x => ∑' n, coef F n (a x) * b x ^ n :=
    funext fun x => (series_value F ha (a x) (b x)).tsum_eq.symm
  rw [he]
  refine Measurable.tsum (fun n => Continuous.measurable ?_)
  have h := (smooth_slice_derivatives F ha hf n).continuous.comp
    (h1.prodMk (continuous_const (y := (0:ℝ))))
  apply Continuous.mul _ (h2.pow n)
  apply continuous_const.mul (f := fun _ => (n.factorial:ℂ)⁻¹)
  simpa [Function.comp_def] using h

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

def event (y : Space) (t : ℝ) : Spacetime :=
  WithLp.toLp 2 (Fin.snoc y.ofLp t : Axis → ℝ)

@[simp] lemma event_time (y : Space) (t : ℝ) : time (event y t) = t := by
  exact Fin.snoc_last (α := fun _ : Axis => ℝ) t y.ofLp

@[simp] lemma event_spatial (y : Space) (t : ℝ) : spatial (event y t) = y := by
  ext i
  simp [event, spatial]

@[simp] lemma event_eq (x : Spacetime) : event (spatial x) (time x) = x := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact event_time (spatial x) (time x)
  · exact Fin.snoc_castSucc (α := fun _ : Axis => ℝ) (time x) (spatial x).ofLp j

@[simp] lemma time_sub (x y : Spacetime) : time (x-y) = time x - time y := rfl
@[simp] lemma spatial_sub (x y : Spacetime) : spatial (x-y) = spatial x - spatial y := rfl
@[simp] lemma time_add (x y : Spacetime) : time (x+y) = time x + time y := rfl
@[simp] lemma spatial_add (x y : Spacetime) : spatial (x+y) = spatial x + spatial y := rfl

lemma event_smooth : ContDiff ℝ ∞ (uncurry event) := by
  refine contDiff_euclidean.mpr fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change ContDiff ℝ ∞ (fun x : Space × ℝ => time (event x.1 x.2))
    simp only [event_time]
    exact contDiff_snd
  · change ContDiff ℝ ∞ (fun x : Space × ℝ => spatial (event x.1 x.2) j)
    simp only [event_spatial]
    exact (contDiff_piLp_apply 2 (i := j)).comp contDiff_fst

lemma time_cont : Continuous time := PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis
lemma space_cont : Continuous spatial :=
  (PiLp.continuous_toLp 2 (fun _ : SpaceAxis => ℝ)).comp
    (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i.castSucc)

def singletonPoint (x : Spacetime) : Points 1 := WithLp.toLp 2 fun _ => x

lemma singleton_integral (f : Points 1 → ℂ) :
    (∫ x, f x) = ∫ y, f (singletonPoint y) := by
  rw [← (YMScaling.tuple_preserves 1).integral_comp' f]
  let e := MeasurableEquiv.funUnique (Fin 1) Spacetime
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique _ _
  exact (he.symm e).integral_comp' (fun y => f (WithLp.toLp 2 y)) |>.symm

section
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

def amp (l : T.labels.carrier) (f : YangMills.TestFunction) : ℂ :=
  inner ℂ T.theory.fields.vacuum.1 (T.theory.fields.field l f T.theory.fields.vacuum).1

def tagval (a : T.Tag) : T.labels.carrier := T.toLabel a.1 a.2

/-- Time is parametrized so real arguments give Euclidean correlations. -/
def one (a : T.Tag) (y : Space) (z : ℂ) : ℂ :=
  T.continuation (fun _ : Fin 1 => a) (fun _ => z * Complex.I) (fun _ => y)

def realKernel (a : T.Tag) (x : Spacetime) : ℂ :=
  one T a (spatial x) (-(time x:ℂ)*Complex.I)

def euclidean (a : T.Tag) (p : Space × ℝ) : ℂ := one T a p.1 p.2

lemma one_entire (hr : T.Reconstructed) (a : T.Tag) (y : Space) :
    Differentiable ℂ (one T a y) := by
  have h : Hierarchy.orderedTube 1 = univ :=
    eq_univ_of_forall fun _ _ _ hij => (not_lt_of_ge (le_of_eq (Subsingleton.elim _ _)) hij).elim
  have h1 := hr.analytic (fun _ : Fin 1 => a) (fun _ => y)
  rw [h,differentiableOn_univ] at h1
  exact h1.comp (show Differentiable ℂ (fun z : ℂ => fun _ : Fin 1 => z * Complex.I) by fun_prop)

lemma euclidean_eq (hr : T.Reconstructed) (a : T.Tag) (p : Space × ℝ) :
    euclidean T a p =
      T.correlation (some T.selected) (fun _ : Fin 1 => a) (singletonPoint (event p.1 p.2)) := by
  rw [← hr.root]
  · have h1 : Hierarchy.imaginaryTimes (singletonPoint (event p.1 p.2)) =
        fun _ => (p.2:ℂ) * Complex.I := by
      funext i
      change ((time (event p.1 p.2):ℝ):ℂ) * Complex.I = _
      rw [event_time]
    have h2 : Hierarchy.spatialPoints (singletonPoint (event p.1 p.2)) =
        fun _ => p.1 := by funext i; exact event_spatial p.1 p.2
    rw [h1,h2]
    rfl
  · exact fun _ _ hij => (not_lt_of_ge (le_of_eq (Subsingleton.elim _ _)) hij).elim

lemma one_smooth (hr : T.Reconstructed) (a : T.Tag) : ContDiff ℝ ∞ (euclidean T a) := by
  have h := hr.smooth (some T.selected) (fun _ : Fin 1 => a)
  have he : (WilsonFamily.separated 1 : Set (Points 1)) = univ :=
    eq_univ_of_forall fun _ _ _ _ => Subsingleton.elim _ _
  rw [he,contDiffOn_univ] at h
  have hs : ContDiff ℝ ∞ singletonPoint :=
    (contDiff_piLp 2).mpr fun _ => contDiff_id
  rw [show euclidean T a = _ from funext (euclidean_eq T hr a)]
  exact h.comp (hs.comp event_smooth)

lemma realKernel_measurable (hr : T.Reconstructed) (a : T.Tag) :
    Measurable (realKernel T a) :=
  measurable_trace (one T a) (one_entire T hr a) (one_smooth T hr a) spatial
    (fun x => -(time x : ℂ) * Complex.I) space_cont
    ((Complex.continuous_ofReal.comp time_cont).neg.mul continuous_const)

lemma one_integral (hr : T.Reconstructed) (a : T.Tag) (f : YangMills.TestFunction) :
    (∫ x, realKernel T a x * f x) = amp T (tagval T a) f := by
  have hb := hr.boundary (fun _ : Fin 1 => a) (fun _ => 0)
    (fun _ _ hij => (not_lt_of_ge (le_of_eq (Subsingleton.elim _ _)) hij).elim) (fun _ => f)
  have he (r : ℝ) :
      (∫ x : Points 1, T.continuation (fun _ : Fin 1 => a)
        (Hierarchy.complexShift r (fun _ => 0) x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest (fun _ => f) x)
        = ∫ x, realKernel T a x * f x := by
    rw [singleton_integral]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    have ht : Hierarchy.tensorTest (fun _ => f) (singletonPoint x) = f x := by
      rw [Hierarchy.tensorTest, Fintype.prod_unique]
      rfl
    dsimp only
    rw [ht]
    unfold realKernel one Hierarchy.complexShift Hierarchy.spatialPoints singletonPoint
    simp [mul_assoc]
  simp_rw [he] at hb
  have h := tendsto_nhds_unique tendsto_const_nhds hb
  rw [FieldSystem.vacuumExpectation, List.ofFn_succ, List.ofFn_zero, FieldSystem.vector,
    FieldSystem.vector] at h
  exact h

end
end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

lemma extend_real {A B : ℂ → ℂ} (ha : Differentiable ℂ A) (hb : Differentiable ℂ B)
    (h : ∀ t : ℝ, A t = B t) : A = B := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t hp
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < t from hp))
  have he : ∃ᶠ z in 𝓝[≠] (0:ℂ), A z = B z :=
    ht.frequently (Eventually.of_forall h).frequently
  have HA : AnalyticOnNhd ℂ A univ := fun z _ => ha.analyticAt z
  have HB : AnalyticOnNhd ℂ B univ := fun z _ => hb.analyticAt z
  exact funext fun z => HA.eqOn_of_preconnected_of_frequently_eq HB
    isPreconnected_univ (mem_univ 0) he (mem_univ z)

section
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

include hr

lemma real_patches (a : T.Tag) {R : ℝ} (hR : 0 < R) :
    ∃ G : Set Space, IsOpen G ∧ Dense G ∧ ∀ x : Spacetime, spatial x ∈ G → |time x| < R →
      ContinuousAt (realKernel T a) x := by
  obtain ⟨G,ho,hd,hc⟩ := patch (one T a) (one_entire T hr a) (one_smooth T hr a) hR
  refine ⟨G,ho,hd,fun x hx ht => ?_⟩
  let ψ := fun x : Spacetime => (spatial x, -(time x : ℂ) * Complex.I)
  have he : Continuous ψ :=
    space_cont.prodMk ((Complex.continuous_ofReal.comp time_cont).neg.mul continuous_const)
  exact (hc (spatial x) hx (ψ x).2 (by simpa [ψ] using ht)).comp (f := ψ) he.continuousAt

/-- Arity-one uniqueness. We compare kernels on common open patches only.
No global local-integrability property of the analytic continuation is used. -/
theorem compare_one (a b c : T.Tag) (u v : ℂ) (q : Space)
    (h : ∀ f : YangMills.TestFunction,
      amp T (tagval T c) f = u * (∫ x, realKernel T a (x-event q 0) * f x)
        + v * amp T (tagval T b) f) :
    ∀ y z, one T c y z = u * one T a (y-q) z + v * one T b y z := by
  obtain ⟨A,_,da,ca⟩ := real_patches T hr a zero_lt_one
  obtain ⟨B,ob,db,cb⟩ := real_patches T hr b zero_lt_one
  obtain ⟨D,od,dd,cd⟩ := real_patches T hr c zero_lt_one
  let G := D ∩ B ∩ ((Homeomorph.subRight q) ⁻¹' A)
  have hd : Dense G :=
    (dd.inter_of_isOpen_left db od).inter_of_isOpen_left
      (da.preimage (Homeomorph.subRight q).isOpenMap) (od.inter ob)
  have H (y : Space) (hy : y ∈ G) :
      one T c y = fun z => u * one T a (y-q) z + v * one T b y z := by
    refine extend_time (one_entire T hr c y)
      ((differentiable_const _).mul (one_entire T hr a (y-q)) |>.add
        ((differentiable_const _).mul (one_entire T hr b y))) ?_
    intro t ht
    let x := event y t
    have hc : ContinuousAt (realKernel T c) x :=
      cd x (by simpa [x] using hy.1.1) (by simpa [x] using ht)
    have hb : ContinuousAt (realKernel T b) x :=
      cb x (by simpa [x] using hy.1.2) (by simpa [x] using ht)
    have ha : ContinuousAt (realKernel T a) (x-event q 0) :=
      ca _ (by simpa [x] using (show y-q ∈ A from hy.2)) (by simpa [x] using ht)
    have Hc := spot_limit (realKernel_measurable T hr c) hc
    have Hb := spot_limit (realKernel_measurable T hr b) hb
    have Ha := spot_limit ((realKernel_measurable T hr a).comp
      (measurable_id.sub (measurable_const (a := event q 0))))
      (ha.comp (f := fun z => z - event q 0) (continuousAt_id.sub continuousAt_const))
    have hlim := (Ha.const_mul u).add (Hb.const_mul v)
    have eq : realKernel T c x = u * realKernel T a (x-event q 0) + v * realKernel T b x := by
      apply tendsto_nhds_unique Hc
      refine hlim.congr' (Eventually.of_forall fun n => ?_)
      dsimp only
      rw [one_integral T hr c, one_integral T hr b, h]
      rfl
    simpa [realKernel,x] using eq
  have He (t : ℝ) : ∀ y, one T c y t = u * one T a (y-q) t + v * one T b y t := by
    have hc : Continuous (fun y : Space => one T c y t) :=
      (one_smooth T hr c).continuous.comp (continuous_id.prodMk continuous_const)
    have ha : Continuous (fun y : Space => one T a (y-q) t) :=
      (one_smooth T hr a).continuous.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
    have hb : Continuous (fun y : Space => one T b y t) :=
      (one_smooth T hr b).continuous.comp (continuous_id.prodMk continuous_const)
    have hcl := isClosed_eq hc (((continuous_const (y := u)).mul ha).add ((continuous_const (y := v)).mul hb))
    exact fun y => closure_minimal (s := G)
      (fun p hp => congrFun (H p hp) t) hcl (hd y)
  intro y z
  exact congrFun (extend_real (one_entire T hr c y)
    ((differentiable_const u).mul (one_entire T hr a (y-q)) |>.add
       ((differentiable_const v).mul (one_entire T hr b y))) (fun t => He t y)) z

end
end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMProjected

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2e08b2049145178378d55760d403c94217220c70/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H1.lean#L19-L118 (via LTS Wiki)
lemma continuous_time : Continuous time :=
  PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis

lemma continuous_spatial : Continuous spatial :=
  (PiLp.continuous_toLp 2 (fun _ : SpaceAxis => ℝ)).comp
    (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i.castSucc)

lemma measurableSet_forwardCone_compl : MeasurableSet (forwardConeᶜ : Set Spacetime) :=
  (isClosed_le continuous_spatial.norm continuous_time).isOpen_compl.measurableSet

lemma measurableSet_energyBand (m : ℕ) :
    MeasurableSet {p : Spacetime | 0 < time p ∧ time p < (m : ℝ) + 1} :=
  ((isOpen_lt continuous_const continuous_time).inter
    (isOpen_lt continuous_time continuous_const)).measurableSet

lemma diagonal_eq_zero_of_proj_eq_zero {H : HilbertSpace}
    (E : EnergyMomentumMeasure H) (state : H.carrier) {s : Set Spacetime}
    (hs : MeasurableSet s) (hproj : E.projection s = 0) :
    E.diagonal state s = 0 := by
  have hreal : (E.diagonal state).real s = 0 := by
    have hid := E.diagonalIdentity hs state
    rw [hproj, zero_apply, inner_zero_right] at hid
    exact Complex.ofReal_eq_zero.mp hid
  have hne : E.diagonal state s ≠ ⊤ := MeasureTheory.measure_ne_top (E.diagonal state) s
  rw [MeasureTheory.Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
  exact hreal.resolve_right hne

lemma compl_zero_subset_cone_union_bands :
    ({0} : Set Spacetime)ᶜ ⊆
      forwardConeᶜ ∪ ⋃ m : ℕ, {p : Spacetime | 0 < time p ∧ time p < (m : ℝ) + 1} := by
  intro p hp
  by_cases hcone : p ∈ forwardCone
  · right
    have htime_pos : 0 < time p := by
      by_contra hle
      push Not at hle
      have hsp_le : ‖spatial p‖ ≤ 0 := le_trans hcone hle
      have hsp_zero : spatial p = 0 := norm_le_zero_iff.mp hsp_le
      have htime_zero : time p = 0 := le_antisymm hle (le_trans (norm_nonneg _) hcone)
      apply hp
      rw [mem_singleton_iff]
      ext a
      refine Fin.lastCases ?_ ?_ a
      · exact htime_zero
      · intro i
        have hi := congrArg (fun v : Space => v i) hsp_zero
        exact hi
    exact mem_iUnion.mpr ⟨Nat.floor (time p), htime_pos, Nat.lt_floor_add_one (time p)⟩
  · left
    exact hcone

lemma diagonal_compl_zero_eq_zero {H : HilbertSpace} {L : FieldLabels}
    (T : WightmanTheory H L) (hw0 : T.W0)
    (hvan : ∀ m : ℕ, T.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} = 0)
    (state : H.carrier) :
    T.energyMomentum.diagonal state ({0}ᶜ) = 0 := by
  refine measure_mono_null compl_zero_subset_cone_union_bands ?_
  refine measure_union_null ?_ ?_
  · exact diagonal_eq_zero_of_proj_eq_zero T.energyMomentum state
      measurableSet_forwardCone_compl hw0.positiveEnergy
  · refine measure_iUnion_null fun m => ?_
    exact diagonal_eq_zero_of_proj_eq_zero T.energyMomentum state
      (measurableSet_energyBand m) (hvan m)

lemma translation_invariant_of_zero_bands {H : HilbertSpace} {L : FieldLabels}
    (T : WightmanTheory H L) (hw0 : T.W0)
    (hvan : ∀ m : ℕ, T.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} = 0)
    (state : H.carrier) (x : Spacetime) :
    T.translations.operator x state = state := by
  have hnull := diagonal_compl_zero_eq_zero T hw0 hvan state
  have hae : ∀ᵐ p ∂(T.energyMomentum.diagonal state), p = 0 := by
    rw [MeasureTheory.ae_iff]
    exact hnull
  have hchar : charFun (T.energyMomentum.diagonal state) x =
      charFun (T.energyMomentum.diagonal state) 0 := by
    rw [MeasureTheory.charFun_apply, MeasureTheory.charFun_apply]
    refine MeasureTheory.integral_congr_ae (hae.mono fun p hp => ?_)
    simp [hp]
  have hinner : inner ℂ state (T.translations.operator x state) = inner ℂ state state := by
    calc
      inner ℂ state (T.translations.operator x state)
          = charFun (T.energyMomentum.diagonal state) x := (hw0.spectralRepresentation state x).symm
      _ = charFun (T.energyMomentum.diagonal state) 0 := hchar
      _ = inner ℂ state (T.translations.operator 0 state) := hw0.spectralRepresentation state 0
      _ = inner ℂ state state := by rw [T.translations.identity, ContinuousLinearMap.id_apply]
  have hnorm_sq : ‖T.translations.operator x state - state‖ ^ 2 = 0 := by
    have hre : RCLike.re (inner ℂ (T.translations.operator x state) state) = ‖state‖ ^ 2 := by
      rw [inner_re_symm, hinner, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [norm_sub_sq (𝕜 := ℂ), T.translations.unitary x state, hre]
    ring
  have hnorm : ‖T.translations.operator x state - state‖ = 0 := sq_eq_zero_iff.mp hnorm_sq
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

lemma exists_smul_vacuum {H : HilbertSpace} {L : FieldLabels}
    (T : WightmanTheory H L) (hw0 : T.W0)
    (hvan : ∀ m : ℕ, T.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} = 0)
    (state : H.carrier) :
    ∃ c : ℂ, c • T.fields.vacuum.1 = state :=
  hw0.uniqueVacuum state (translation_invariant_of_zero_bands T hw0 hvan state)
end YMProjected
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

def Collapsed : Prop := ∀ w : T.H.carrier, ∃ c : ℂ, c • T.theory.fields.vacuum.1 = w

abbrev Obs := T.labels.carrier
abbrev Sym := T.theory.poincare.Symmetry

def trans (q : Spacetime) : Obs T ≃ₗ[ℂ] Obs T :=
  T.theory.poincare.onLabels (T.theory.poincare.pureTranslation q)

def ampLin : Obs T →ₗ[ℂ] (YangMills.TestFunction → ℂ) where
  toFun := amp T
  map_add' l m := by
    funext f
    simp [amp]
  map_smul' c l := by
    funext f
    simp [amp]

lemma amp_at (l : Obs T) (f : YangMills.TestFunction) : amp T l f = ampLin T l f := rfl

include hr in
lemma amp_faithful (h0 : Collapsed T) : Injective (ampLin T) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro l hl
  by_contra hn
  obtain ⟨f,hf⟩ := hr.faithful l hn
  apply hf
  let Ω := T.theory.fields.vacuum
  let A := T.theory.fields.field l f
  obtain ⟨c,hc⟩ := h0 (A Ω).1
  have he : inner ℂ Ω.1 (A Ω).1 = 0 := congrFun hl f
  have hnorm : ‖Ω.1‖ = 1 := hr.wightman.w1.domain.normalizedVacuum
  have hz : c = 0 := by
    rw [← hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm] at he
    simpa using he
  have hv : A Ω = 0 := Subtype.ext (by rw [← hc, hz, zero_smul]; rfl)
  apply LinearMap.ext
  intro w
  obtain ⟨a,ha⟩ := h0 w.1
  have hw : w = a • Ω := Subtype.ext ha.symm
  change A w = 0
  rw [hw, map_smul, hv, smul_zero]

include hr in
lemma amp_cov (s : Sym T) (l : Obs T) (f : YangMills.TestFunction) :
    amp T (T.theory.poincare.onLabels s l) (T.theory.poincare.onTests s f) = amp T l f := by
  let U : T.H.carrier →ₗᵢ[ℂ] T.H.carrier :=
    ⟨(T.theory.poincare.onStates s).toLinearMap,T.theory.poincare.unitary s⟩
  let Ω := T.theory.fields.vacuum
  have hv := hr.wightman.w2.vacuumInvariant s
  have he := hr.wightman.w2.fieldCovariance s l f Ω
  have hp : (⟨T.theory.poincare.onStates s Ω.1, hr.wightman.w2.domainInvariant s Ω.2⟩ :
      T.theory.fields.domain) = Ω := Subtype.ext hv
  rw [hp] at he
  have h := U.inner_map_map Ω.1 (T.theory.fields.field l f Ω).1
  change inner ℂ (T.theory.poincare.onStates s T.theory.fields.vacuum.1)
    (T.theory.poincare.onStates s (T.theory.fields.field l f Ω).1) = _ at h
  rw [hv,he] at h
  exact h

lemma translate_test (q : Spacetime) (f : YangMills.TestFunction) (x : Spacetime) :
    T.theory.poincare.onTests (T.theory.poincare.pureTranslation q) f x = f (x-q) := by
  obtain ⟨h₁,h₂⟩ := T.theory.poincare.translationCoordinates q
  rw [T.theory.poincare.pullback,h₁,h₂,inv_one]
  rfl

include hr in
lemma amp_translate (a : T.Tag) (q : Spacetime) (f : YangMills.TestFunction) :
    amp T (trans T q (tagval T a)) f = ∫ x, realKernel T a (x-q) * f x := by
  let f' := T.theory.poincare.onTests (T.theory.poincare.pureTranslation (-q)) f
  have h := amp_cov T hr (T.theory.poincare.pureTranslation q) (tagval T a) f'
  have he : T.theory.poincare.onTests (T.theory.poincare.pureTranslation q) f' = f := by
    ext x
    unfold f'
    rw [translate_test, translate_test, sub_neg_eq_add, sub_add_cancel]
  rw [he, ← one_integral T hr] at h
  rw [← integral_add_left_eq_self (fun x => realKernel T a (x-q) * f x) q]
  change amp T (T.theory.poincare.onLabels (T.theory.poincare.pureTranslation q) (tagval T a)) f = _
  rw [h]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  unfold f'
  dsimp only
  rw [translate_test, sub_neg_eq_add, add_sub_cancel_left, add_comm x q]

def rep (h : T.Reconstructed) (l : Obs T) : T.Tag :=
  Classical.choose (h.covers l)

lemma rep_val (l : Obs T) : tagval T (rep T hr l) = l := Classical.choose_spec (hr.covers l)

lemma event_zero : event 0 0 = 0 := by
  simpa only [show time (0:Spacetime) = 0 by rfl, show spatial (0:Spacetime) = 0 by rfl]
    using event_eq 0

include hr in
lemma one_linear (a b c : T.Tag) (u v : ℂ)
    (h : tagval T c = u • tagval T a + v • tagval T b) :
    ∀ y z, one T c y z = u * one T a y z + v * one T b y z := by
  have he := compare_one T hr a b c u v 0 (by
    intro f
    simp only [event_zero,sub_zero,one_integral T hr,amp_at,h,map_add,map_smul,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul])
  simpa only [sub_zero] using he

def kernel : Obs T →ₗ[ℂ] (Space → ℂ → ℂ) where
  toFun := fun l => one T (rep T hr l)
  map_add' l m := by
    funext y z
    have e := one_linear T hr (rep T hr l) (rep T hr m) (rep T hr (l+m)) 1 1
      (by simp [rep_val]) y z
    simp only [one_mul] at e; exact e
  map_smul' c l := by
    funext y z
    have e := one_linear T hr (rep T hr l) (rep T hr l) (rep T hr (c • l)) c 0
      (by simp [rep_val]) y z
    simp only [zero_mul,add_zero] at e; exact e

lemma kernel_tag (a : T.Tag) : kernel T hr (tagval T a) = one T a := by
  funext y z
  have e := one_linear T hr a a (rep T hr (tagval T a)) 1 0 (by simp [rep_val]) y z
  simp only [one_mul,zero_mul,add_zero] at e; exact e

def eu (l : Obs T) : Space × ℝ → ℂ := fun p => kernel T hr l p.1 p.2
def euMap : Obs T →ₗ[ℂ] (Space × ℝ → ℂ) where
  toFun := eu T hr
  map_add' l m := by funext p; simp [eu]
  map_smul' c l := by funext p; simp [eu]

lemma eu_tag (a : T.Tag) : euMap T hr (tagval T a) = euclidean T a := by
  funext p
  change kernel T hr (tagval T a) p.1 p.2 = _
  rw [kernel_tag]
  rfl

lemma eu_cont (l : Obs T) : Continuous (euMap T hr l) := (one_smooth T hr (rep T hr l)).continuous

lemma kernel_shift (l : Obs T) (q y : Space) (z : ℂ) :
    kernel T hr (trans T (event q 0) l) y z = kernel T hr l (y-q) z := by
  have h := compare_one T hr (rep T hr l) (rep T hr l)
    (rep T hr (trans T (event q 0) l)) 1 0 q (by
      intro f
      rw [rep_val, one_mul,zero_mul,add_zero]
      simpa only [rep_val] using amp_translate T hr (rep T hr l) (event q 0) f) y z
  simp only [one_mul,zero_mul,add_zero] at h; exact h

lemma eu_inj (h0 : Collapsed T) : Injective (euMap T hr) := by
  intro l m he
  have h : ∀ y, one T (rep T hr l) y = one T (rep T hr m) y :=
    fun y => extend_real (one_entire T hr _ _) (one_entire T hr _ _) fun t => congrFun he (y,t)
  apply amp_faithful T hr h0
  funext f
  have h' : (∫ x, realKernel T (rep T hr l) x * f x) =
      ∫ x, realKernel T (rep T hr m) x * f x := by simp only [realKernel,h]
  rw [one_integral T hr, one_integral T hr,rep_val,rep_val] at h'
  exact h'

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

/-- The parameter set of a continuous map into the covered space always contains
a nonempty open patch whose image lies in a single finite grade. -/
lemma grade_patch {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)
    {X Y : Type} [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    (M : Obs T →ₗ[ℂ] (Y → ℂ)) (hm : Injective M) (f : X → Obs T)
    (hf : Continuous (M ∘ f)) :
    ∃ (d : ℕ) (U : Set X), IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ U, f x ∈ LinearMap.range (T.toLabel d) := by
  let V := fun d => LinearMap.range (M.comp (T.toLabel d))
  let S := fun d => (M ∘ f) ⁻¹' (V d : Set (Y → ℂ))
  have hs : ∀ d, IsClosed (S d) := fun d => (V d).closed_of_finiteDimensional.preimage hf
  have hc : ⋃ d, S d = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨⟨d,a⟩,ha⟩ := hr.covers (f x)
    exact mem_iUnion.mpr ⟨d,a,congrArg M ha⟩
  obtain ⟨x,hx⟩ := (dense_iUnion_interior_of_closed hs hc).nonempty
  obtain ⟨d,hd⟩ := mem_iUnion.mp hx
  refine ⟨d,interior (S d),isOpen_interior,⟨x,hd⟩,fun p hp => ?_⟩
  obtain ⟨a,ha⟩ := (show p ∈ S d from interior_subset hp)
  exact ⟨a,hm ha⟩

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

def move (q : Spacetime) : Module.End ℂ (Obs T) := (trans T q).toLinearMap

include hr

lemma move_add (x y : Spacetime) (w : Obs T) :
    move T (x+y) w = move T x (move T y w) := by
  unfold move trans
  rw [T.theory.poincare.translationAdd]
  exact hr.wightman.w2.labelComposition _ _ _

lemma move_zero (w : Obs T) : move T 0 w = w := by
  unfold move trans
  rw [T.theory.poincare.translationZero]
  exact hr.wightman.w2.labelIdentity _

lemma move_comm (x y : Spacetime) : Commute (move T x) (move T y) := by
  apply LinearMap.ext
  intro l
  change move T x (move T y l) = move T y (move T x l)
  rw [← move_add T hr, ← move_add T hr, add_comm x y]

omit hr in
def path (v : Spacetime) (t : ℝ) : Module.End ℂ (Obs T) := move T (t • v)

omit hr in
def orbit (v : Spacetime) (l : Obs T) : Submodule ℂ (Obs T) :=
  Submodule.span ℂ (range fun t => path T v t l)

lemma path_add (v : Spacetime) (t s : ℝ) (l : Obs T) :
    path T v (t+s) l = path T v t (path T v s l) := by
  unfold path
  rw [add_smul, move_add T hr]

lemma path_zero (v : Spacetime) (l : Obs T) : path T v 0 l = l := by
  rw [path, zero_smul, move_zero T hr]

lemma orbit_mem (v : Spacetime) (l : Obs T) : l ∈ orbit T v l :=
  Submodule.subset_span ⟨0,path_zero T hr v l⟩

lemma orbit_map (v : Spacetime) (l : Obs T) (t : ℝ) :
    ∀ x ∈ orbit T v l, path T v t x ∈ orbit T v l := by
  change orbit T v l ≤ (orbit T v l).comap (path T v t)
  apply Submodule.span_le.mpr
  rintro _ ⟨r,rfl⟩
  exact Submodule.subset_span (s := range fun t => path T v t l) ⟨t+r,path_add T hr v t r l⟩

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness
open Module Submodule
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2e08b2049145178378d55760d403c94217220c70/proofs/mo-457815.lean#L1541-L1598 (via LTS Wiki)
lemma exists_common_eigenvector {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] {ι : Type*} (A : ι → Module.End ℂ E)
    (hcomm : ∀ i j, A i ∘ₗ A j = A j ∘ₗ A i) :
    ∀ (n : ℕ) (S : Submodule ℂ E),
      0 < Module.finrank ℂ S → Module.finrank ℂ S ≤ n →
      (∀ i (u : E), u ∈ S → A i u ∈ S) →
      ∃ v : E, v ∈ S ∧ v ≠ 0 ∧ ∃ χ : ι → ℂ, ∀ i, A i v = χ i • v := by
  intro n
  induction n with
  | zero =>
    intro S hpos hle _
    omega
  | succ n ih =>
    intro S hpos hle hinv
    by_cases hscal : ∀ i : ι, ∃ c : ℂ, ∀ u ∈ S, A i u = c • u
    · have hne : S ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hpos; exact lt_irrefl 0 hpos
      obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨v, hvS, hv0, fun i => (hscal i).choose, fun i => (hscal i).choose_spec v hvS⟩
    · push Not at hscal
      obtain ⟨i₀, hi₀⟩ := hscal
      have : Nontrivial S := Module.nontrivial_of_finrank_pos hpos
      set A₀ : Module.End ℂ S := (A i₀).restrict (fun u hu => hinv i₀ u hu)
      obtain ⟨c₀, hc₀⟩ := Module.End.exists_eigenvalue A₀
      have hne_eig : Module.End.eigenspace A₀ c₀ ≠ ⊥ := hc₀
      obtain ⟨⟨u₀, hu₀S⟩, hu₀eig, hu₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_eig
      set S' : Submodule ℂ E :=
        { carrier := {u : E | u ∈ S ∧ A i₀ u = c₀ • u}
          zero_mem' := ⟨S.zero_mem, by simp⟩
          add_mem' := fun ⟨haS, ha⟩ ⟨hbS, hb⟩ => ⟨S.add_mem haS hbS, by simp [ha, hb]⟩
          smul_mem' := fun c _ ⟨haS, ha⟩ =>
            ⟨S.smul_mem c haS, by rw [map_smul, ha, smul_comm]⟩ }
      have hS'le : S' ≤ S := fun _ hu => hu.1
      have hS'lt : S' < S := by
        refine lt_of_le_of_ne hS'le fun heq => ?_
        obtain ⟨u, huS, huNe⟩ := hi₀ c₀
        have huS' : u ∈ S' := heq.symm ▸ huS
        exact huNe huS'.2
      have hfin_lt : Module.finrank ℂ S' < Module.finrank ℂ S :=
        Submodule.finrank_lt_finrank_of_lt hS'lt
      have hS'pos : 0 < Module.finrank ℂ S' := by
        have hmem : u₀ ∈ S' := by
          refine ⟨hu₀S, ?_⟩
          have h1 : A₀ ⟨u₀, hu₀S⟩ = c₀ • ⟨u₀, hu₀S⟩ :=
            Module.End.mem_eigenspace_iff.mp hu₀eig
          exact congrArg Subtype.val h1
        have hu₀0 : u₀ ≠ 0 := fun h => hu₀ne (Subtype.ext h)
        have hne : S' ≠ ⊥ := fun hbot => hu₀0 (by rw [hbot, Submodule.mem_bot] at hmem; exact hmem)
        have : Nontrivial S' := ⟨⟨⟨u₀, hmem⟩, 0, fun h => hu₀0 (congrArg Subtype.val h)⟩⟩
        exact Module.finrank_pos
      have hS'inv : ∀ i (u : E), u ∈ S' → A i u ∈ S' := by
        intro i u ⟨huS, huEq⟩
        refine ⟨hinv i u huS, ?_⟩
        have hc := LinearMap.congr_fun (hcomm i₀ i) u
        simp only [LinearMap.comp_apply] at hc
        rw [hc, huEq, map_smul]
      obtain ⟨v, hvS', hv0, χ, hχ⟩ := ih S' hS'pos (by omega) hS'inv
      exact ⟨v, hS'le hvS', hv0, χ, hχ⟩
end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

lemma sole_eigenvalue {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (A : Module.End ℂ E) (h : ∀ z, A.HasEigenvalue z → z = 1) (w : E) :
    ((A-1)^Module.finrank ℂ E) w = 0 := by
  have he : ⊤ ≤ A.maxGenEigenspace 1 := by
    conv_lhs => rw [← A.iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun z => ?_
    by_cases hz : A.maxGenEigenspace z = ⊥
    · rw [hz]; exact bot_le
    · rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank] at hz
      have hh := h z (Module.End.hasEigenvalue_of_hasGenEigenvalue
        (Module.End.hasGenEigenvalue_iff.mpr hz))
      rw [hh]
  rw [A.maxGenEigenspace_eq_genEigenspace_finrank,Module.End.genEigenspace_nat,one_smul] at he
  exact he (Submodule.mem_top : w ∈ (⊤ : Submodule ℂ E))

def Scalable (v : Spacetime) : Prop :=
  ∀ s : ℝ, 0 < s → ∃ b : ProperLorentz, b.val.val v = s • v

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

/- For each fixed label endomorphism there are only countably many eigenvalues,
even though there is no a priori Hilbert norm on the label space. -/
include hr in
lemma countable_spec (A : Module.End ℂ (Obs T)) : {z | A.HasEigenvalue z}.Countable := by
  let S := {z | A.HasEigenvalue z}
  choose v hv using fun z : S => Module.End.HasEigenvalue.exists_hasEigenvector z.property
  have hi := A.eigenvectors_linearIndependent S v hv
  let D := fun d => {z : S | v z ∈ LinearMap.range (T.toLabel d)}
  have hd (d) : (D d).Finite := by
    let V := LinearMap.range (T.toLabel d)
    let w : D d → V := fun i => ⟨v i.1,i.2⟩
    have hw : LinearIndependent ℂ w :=
      LinearIndependent.of_comp V.subtype (hi.comp (fun i : D d => i.1) Subtype.val_injective)
    exact finite_coe_iff.mp hw.finite
  have hall : (univ : Set S) ⊆ ⋃ d, D d := by
    intro z _
    obtain ⟨⟨d,a⟩,ha⟩ := hr.covers (v z)
    exact mem_iUnion.mpr ⟨d,a,ha⟩
  have hcnt := (countable_iUnion (fun d => (hd d).countable)).mono hall
  exact countable_coe_iff.mp (countable_univ_iff.mp hcnt)

def lorentz (b : ProperLorentz) : Sym T := T.theory.poincare.coordinates.symm (b,0)

lemma intertwine (b : ProperLorentz) (x : Spacetime) :
    lorentz T b * T.theory.poincare.pureTranslation x =
      T.theory.poincare.pureTranslation (b.val.val x) * lorentz T b := by
  let P := T.theory.poincare
  have hp (q : Spacetime) := P.translationCoordinates q
  have hb : P.coordinates (lorentz T b) = (b,0) := P.coordinates.apply_symm_apply _
  apply P.coordinates.injective
  apply Prod.ext
  · apply Subtype.ext
    rw [(P.productCoordinates _ _).1, (P.productCoordinates _ _).1,
      (hp x).1,(hp (b.val.val x)).1, mul_one,one_mul]
  · rw [(P.productCoordinates _ _).2, (P.productCoordinates _ _).2,
      (hp x).2,(hp (b.val.val x)).2, (hp (b.val.val x)).1,hb]
    simp

include hr

lemma move_lorentz (b : ProperLorentz) (q : Spacetime) (l : Obs T) :
    T.theory.poincare.onLabels (lorentz T b) (move T q l) =
      move T (b.val.val q) (T.theory.poincare.onLabels (lorentz T b) l) := by
  let P := T.theory.poincare
  change P.onLabels _ (P.onLabels (P.pureTranslation q) l) =
    P.onLabels (P.pureTranslation _) (P.onLabels _ l)
  rw [← hr.wightman.w2.labelComposition, ← hr.wightman.w2.labelComposition,intertwine]

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

section
variable {E : Type} [AddCommGroup E] [Module ℂ E]

lemma higher_zero {A : Module.End ℂ E} {x : E} {n m : ℕ} (h : (A^n) x = 0)
    (hn : n ≤ m) : (A^m) x = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm,pow_add,Module.End.mul_apply,h,map_zero]

lemma compose_unipotent {A B : Module.End ℂ E} {m n : ℕ} (h : Commute A B)
    {x : E} (hA : ((A-1)^m) x = 0) (hB : ((B-1)^n) x = 0) :
    ((A*B-1)^(m+n)) x = 0 := by
  let X := A-1
  let Y := A*(B-1)
  have hc : Commute A (B-1) := h.sub_right (Commute.one_right _)
  have hxy : Commute X Y := ((Commute.refl A).mul_right hc).sub_left (Commute.one_left _)
  have hsum : A*B-1 = X+Y := by unfold X Y; rw [mul_sub,mul_one]; abel
  rw [hsum,hxy.add_pow,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← nsmul_eq_mul',LinearMap.smul_apply]
  suffices (X^j * Y^(m+n-j)) x = 0 by rw [this,smul_zero]
  by_cases hj : m ≤ j
  · rw [((hxy.pow_left j).pow_right _).eq,Module.End.mul_apply]
    have hx : (X^j) x = 0 := higher_zero hA hj
    rw [hx,map_zero]
  · unfold Y
    rw [hc.mul_pow,Module.End.mul_apply,Module.End.mul_apply,higher_zero hB (by omega),
      map_zero,map_zero]

end

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

include hr

lemma move_sum {x y : Spacetime} {l : Obs T} {m n : ℕ}
    (hx : ((move T x-1)^m) l = 0) (hy : ((move T y-1)^n) l = 0) :
    ((move T (x+y)-1)^(m+n)) l = 0 := by
  have he : move T (x+y) = move T x * move T y :=
    LinearMap.ext (fun w => move_add T hr x y w)
  rw [he]
  exact compose_unipotent (move_comm T hr x y) hx hy

lemma move_conjugate (b : ProperLorentz) (x : Spacetime) (l : Obs T) (k : ℕ) :
    T.theory.poincare.onLabels (lorentz T b) (((move T x-1)^k) l) =
      ((move T (b.val.val x)-1)^k) (T.theory.poincare.onLabels (lorentz T b) l) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,LinearMap.sub_apply,
      LinearMap.sub_apply,Module.End.one_apply,Module.End.one_apply,map_sub,move_lorentz T hr,ih]

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

lemma as_lorentz (M : Matrix Axis Axis ℝ) (hd : M.det = 1)
    (hq : ∀ x : Spacetime, minkowskiSquare ((Matrix.toLpLin 2 2 M) x) = minkowskiSquare x)
    (ht : ∀ x : Spacetime, 0 ≤ minkowskiSquare x →
      (0 ≤ time ((Matrix.toLpLin 2 2 M) x) ↔ 0 ≤ time x)) :
    ∃ b : ProperLorentz, ∀ x, b.val.val x = (Matrix.toLpLin 2 2 M) x := by
  have he : LinearMap.det (Matrix.toLpLin 2 2 M) = 1 := by
    rw [Matrix.toLpLin_eq_toLin,LinearMap.det_toLin,hd]
  let e := ((Matrix.toLpLin 2 2 M).equivOfDetNeZero (by rw [he]; norm_num)).toContinuousLinearEquiv
  let L := (ContinuousLinearEquiv.unitsEquiv ℝ Spacetime).symm e
  have hf (x : Spacetime) : x ∈ forwardCone ↔ 0 ≤ minkowskiSquare x ∧ 0 ≤ time x := by
    change ‖spatial x‖ ≤ time x ↔ 0 ≤ time x ^ 2 - ‖spatial x‖ ^ 2 ∧ _
    constructor
    · intro h
      exact ⟨sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h 2),(norm_nonneg _).trans h⟩
    · rintro ⟨h,h'⟩; nlinarith
  refine ⟨⟨L,he,hq,fun x => ?_⟩,fun _ => rfl⟩
  change (Matrix.toLpLin 2 2 M) x ∈ forwardCone ↔ _
  rw [hf,hf,hq]
  exact and_congr_right (ht x)

lemma msq (x : Spacetime) : minkowskiSquare x =
    x 3 ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  rw [minkowskiSquare,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  rfl

def boostMatrix (a b : ℝ) : Matrix Axis Axis ℝ :=
  !![a,0,0,b; 0,1,0,0; 0,0,1,0; b,0,0,a]

def cycleMatrix : Matrix Axis Axis ℝ :=
  !![0,0,1,0; 1,0,0,0; 0,1,0,0; 0,0,0,1]

lemma boost_det (a b : ℝ) : (boostMatrix a b).det = a^2-b^2 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [boostMatrix, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    Fin.lt_def, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  ring_nf
  change a^2-b*1*b = a^2-b^2
  ring

lemma cycle_det : cycleMatrix.det = 1 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [cycleMatrix, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    Fin.lt_def, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  exact Or.inl rfl

lemma boost_action (a b : ℝ) (x : Spacetime) :
    (Matrix.toLpLin 2 2 (boostMatrix a b)) x =
      WithLp.toLp 2 ![a*x 0 + b*x 3, x 1, x 2, b*x 0 + a*x 3] := by
  ext i
  fin_cases i <;> simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_four,
    boostMatrix]

lemma boost (a b : ℝ) (h : a^2-b^2 = 1) (hm : 0 < a-b) (hp : 0 < a+b) :
    ∃ B : ProperLorentz, ∀ x : Spacetime, B.val.val x =
      WithLp.toLp 2 ![a*x 0 + b*x 3, x 1, x 2, b*x 0 + a*x 3] := by
  suffices hh : ∃ B : ProperLorentz, ∀ x : Spacetime,
      B.val.val x = (Matrix.toLpLin 2 2 (boostMatrix a b)) x by
    obtain ⟨B,hB⟩ := hh
    exact ⟨B,fun x => (hB x).trans (boost_action a b x)⟩
  refine as_lorentz _ ((boost_det _ _).trans h) ?_ ?_
  · intro x
    rw [msq,msq,boost_action]
    change (b*x 0 + a*x 3)^2 - ((a*x 0 + b*x 3)^2 + (x 1)^2 + (x 2)^2) = _
    linear_combination (x 3 ^ 2 - x 0 ^ 2) * h
  · intro x hx
    rw [msq] at hx
    rw [boost_action]
    change 0 ≤ b*x 0+a*x 3 ↔ 0 ≤ x 3
    have hh : x 0 ^ 2 ≤ x 3 ^ 2 := by nlinarith [sq_nonneg (x 1),sq_nonneg (x 2)]
    constructor
    · intro ht
      by_contra! hneg
      have h1 : x 3 - x 0 ≤ 0 := by nlinarith
      have h2 : x 3 + x 0 ≤ 0 := by nlinarith
      rcases h1.eq_or_lt with he|hl
      · nlinarith [mul_neg_of_pos_of_neg hp (show x 3+x 0 < 0 by linarith)]
      · nlinarith [mul_neg_of_pos_of_neg hm hl, mul_nonpos_of_nonneg_of_nonpos hp.le h2]
    · intro ht
      have h1 : 0 ≤ x 3 - x 0 := by nlinarith
      have h2 : 0 ≤ x 3 + x 0 := by nlinarith
      nlinarith [mul_nonneg hm.le h1,mul_nonneg hp.le h2]

lemma cycle_action (x : Spacetime) : (Matrix.toLpLin 2 2 cycleMatrix) x =
    WithLp.toLp 2 ![x 2,x 0,x 1,x 3] := by
  ext i
  fin_cases i <;> simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_four,
    cycleMatrix]

def axis (i : Axis) : Spacetime := EuclideanSpace.single i 1

lemma cycle_axes : ∃ B : ProperLorentz, B.val.val (axis 0) = axis 1 ∧
    B.val.val (axis 1) = axis 2 := by
  have hm (x : Spacetime) : minkowskiSquare ((Matrix.toLpLin 2 2 cycleMatrix) x) = minkowskiSquare x := by
    rw [msq,msq,cycle_action]
    change x 3 ^ 2 - (x 2 ^ 2 + x 0 ^ 2 + x 1 ^ 2) = _
    ring
  obtain ⟨B,hB⟩ := as_lorentz _ cycle_det hm (by intro x _; rw [cycle_action]; rfl)
  refine ⟨B,?_ ,?_⟩ <;> rw [hB,cycle_action] <;> ext i <;> fin_cases i <;>
    norm_num [axis,EuclideanSpace.single,PiLp.single_apply,Fin.ext_iff]

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

def plusRay : Spacetime := WithLp.toLp 2 ![(1:ℝ),0,0,1]
def minusRay : Spacetime := WithLp.toLp 2 ![(-1:ℝ),0,0,1]

lemma boost_exists (s : ℝ) (hs : 0 < s) :
    ∃ B : ProperLorentz, B.val.val plusRay = s • plusRay ∧
                       B.val.val minusRay = s⁻¹ • minusRay := by
  let a := (s + s⁻¹)/2
  let b := (s - s⁻¹)/2
  have h : a^2-b^2=1 := by unfold a b; field_simp; ring
  have hm : a-b = s⁻¹ := by unfold a b;ring
  have hp : a+b = s := by unfold a b;ring
  obtain ⟨B,hB⟩ := boost a b h (hm.symm ▸ inv_pos.mpr hs) (hp.symm ▸ hs)
  refine ⟨B,?_,?_⟩ <;> rw [hB] <;> ext i <;> fin_cases i
  · change a*1+b*1 = s*1;linarith
  · change (0:ℝ)=s*0;ring
  · change (0:ℝ)=s*0;ring
  · change b*1+a*1 = s*1;linarith
  · change a*(-1)+b*1 = s⁻¹*(-1);linarith
  · change (0:ℝ)=s⁻¹*0;ring
  · change (0:ℝ)=s⁻¹*0;ring
  · change b*(-1)+a*1 = s⁻¹*1;linarith

lemma scale_plus : Scalable plusRay := by
  intro s hs
  obtain ⟨b,hb,_⟩ := boost_exists s hs
  exact ⟨b,hb⟩

lemma scale_minus : Scalable minusRay := by
  intro s hs
  obtain ⟨b,_,hb⟩ := boost_exists s⁻¹ (inv_pos.mpr hs)
  exact ⟨b,by rwa [inv_inv] at hb⟩

lemma ray_diff : plusRay - minusRay = (2:ℝ) • axis 0 := by
  ext i;fin_cases i <;> norm_num [plusRay,minusRay,axis,EuclideanSpace.single,
    PiLp.single_apply,Fin.ext_iff]

lemma ray_sum : plusRay + minusRay = (2:ℝ) • axis 3 := by
  ext i;fin_cases i <;> norm_num [plusRay,minusRay,axis,EuclideanSpace.single,
    PiLp.single_apply,Fin.ext_iff]

lemma boosted_axis : ∃ B : ProperLorentz, B.val.val (axis 0) =
    (5/4:ℝ) • axis 0 + (3/4:ℝ) • axis 3 := by
  obtain ⟨B,hB⟩ := boost (5/4) (3/4) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨B,?_⟩
  rw [hB]
  ext i;fin_cases i <;> norm_num [axis,EuclideanSpace.single,PiLp.single_apply,Fin.ext_iff]

lemma axis_time : time (axis 0) = 0 := by
  norm_num [axis,EuclideanSpace.single,PiLp.single_apply,Fin.ext_iff,time,timeAxis]

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

def Bound (v : Spacetime) (k : ℕ) : Prop :=
  ∀ t : ℝ, ∀ l : Obs T, ((path T v t - 1)^k) l = 0

include hr

lemma bound_conjugate {v : Spacetime} {k : ℕ} (h : Bound T v k) (B : ProperLorentz) :
    Bound T (B.val.val v) k := by
  intro t l
  obtain ⟨w,rfl⟩ := (T.theory.poincare.onLabels (lorentz T B)).surjective l
  have he := move_conjugate T hr B (t • v) w k
  rw [map_smul] at he
  rw [path,← he,show ((move T (t • v)-1)^k) w = 0 from h t w,map_zero]

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

lemma corr_unit (a : T.Tag) (x : Spacetime) (b : Empty → T.Tag) (y : Empty → Spacetime)
    {n : ℕ} (hn : n = 1) (slots : Fin n ≃ (Unit ⊕ Empty)) :
    T.correlation (some T.selected) (Sum.elim (fun _ => a) b ∘ slots)
      (WithLp.toLp 2 (Sum.elim (fun _ => x) y ∘ slots)) =
    T.correlation (some T.selected) (fun _ : Fin 1 => a) (singletonPoint x) := by
  subst n
  have ha : Sum.elim (fun _ : Unit => a) b ∘ slots = fun _ => a := by
    funext j
    simp only [comp_apply]
    cases slots j with
    | inl => rfl
    | inr i => exact i.elim
  have hx : Sum.elim (fun _ : Unit => x) y ∘ slots = fun _ => x := by
    funext j
    simp only [comp_apply]
    cases slots j with
    | inl => rfl
    | inr i => exact i.elim
  rw [ha,hx]
  rfl

lemma grouped_unit (a : T.Tag) (p : Space × ℝ) (b : Empty → T.Tag) (y : Empty → Spacetime) :
    T.grouped (some T.selected) (fun _ : Unit => a) (fun _ => event p.1 p.2) b y =
      euMap T hr (tagval T a) p := by
  rw [eu_tag,euclidean_eq T hr]
  exact corr_unit T a _ b y (by simp) _

def degreeZero (i : T.Channel 0) : Obs T := T.toLabel 0 (T.actor 0 i)

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

lemma choose_leading (k : ℕ) :
    Tendsto (fun n : ℕ => (n.choose k : ℝ) / (n:ℝ)^k) atTop (𝓝 (k.factorial:ℝ)⁻¹) := by
  apply ((isEquivalent_choose k).div (Asymptotics.IsEquivalent.refl
    (u := fun n : ℕ => (n:ℝ)^k))).symm.tendsto_nhds
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change _ = (n:ℝ)^k / (k.factorial:ℝ) / (n:ℝ)^k
  field_simp

lemma choose_lower {j k : ℕ} (hj : j < k) :
    Tendsto (fun n : ℕ => (n.choose j : ℝ) / (n:ℝ)^k) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop (α := ℝ) (n := k-j) (by omega)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have he (n : ℕ) : (n.choose j : ℝ) / (n:ℝ)^j / (n:ℝ)^(k-j) =
      (n.choose j : ℝ) / (n:ℝ)^k := by
    rw [div_div, ← pow_add,Nat.add_sub_of_le hj.le]
  exact ((choose_leading j).div_atTop ht).congr fun n => he n

section
variable {E : Type} [AddCommGroup E] [Module ℂ E] (A : Module.End ℂ E) (x : E)

lemma newton_sum {k n : ℕ} (hx : ((A-1)^(k+1)) x = 0) (hn : k ≤ n) :
    (A^n) x = ∑ j ∈ Finset.range (k+1), n.choose j • (((A-1)^j) x) := by
  have hf : (A^n) x = ∑ j ∈ Finset.range (n+1), n.choose j • (((A-1)^j) x) := by
    have H := (Commute.one_right (A-1)).add_pow n
    rw [sub_add_cancel] at H
    rw [H,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [one_pow,mul_one,← nsmul_eq_mul',LinearMap.smul_apply]
  rw [hf]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
  intro j _ hj
  rw [Finset.mem_range] at hj
  rw [higher_zero hx (by omega : k+1 ≤ j),smul_zero]

/-- Divide a scalar observation by n^k. Only the leading Newton coefficient survives. -/
theorem leading_limit (f : E →ₗ[ℂ] ℂ) {k : ℕ} (hx : ((A-1)^(k+1)) x = 0) :
    Tendsto (fun n : ℕ => ((n:ℝ)^k)⁻¹ • f ((A^n) x)) atTop
      (𝓝 ((k.factorial:ℝ)⁻¹ • f (((A-1)^k) x))) := by
  let c (j : ℕ) := f (((A-1)^j) x)
  let a (j n : ℕ) := ((n.choose j : ℝ) / (n:ℝ)^k) • c j
  have hl : Tendsto (fun n => ∑ j ∈ Finset.range k, a j n) atTop (𝓝 0) := by
    have hv (j : ℕ) (hj : j ∈ Finset.range k) : Tendsto (a j) atTop (𝓝 (0:ℂ)) := by
      simpa only [zero_smul] using (choose_lower (Finset.mem_range.mp hj)).smul
        (tendsto_const_nhds (x := c j))
    simpa using tendsto_finsetSum (Finset.range k) hv
  have htop : Tendsto (a k) atTop (𝓝 ((k.factorial:ℝ)⁻¹ • c k)) :=
    (choose_leading k).smul tendsto_const_nhds
  have hsum := hl.add htop
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [newton_sum A x hx hn,map_sum,Finset.smul_sum,← Finset.sum_range_succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_nsmul]
  unfold a c
  rw [div_eq_inv_mul,mul_smul,Nat.cast_smul_eq_nsmul]

lemma leading_norm (f : E →ₗ[ℂ] ℂ) {k : ℕ} (hx : ((A-1)^(k+1)) x = 0) :
    Tendsto (fun n : ℕ => ((n:ℝ)^k)⁻¹ * ‖f ((A^n) x)‖) atTop
      (𝓝 ((k.factorial:ℝ)⁻¹ * ‖f (((A-1)^k) x)‖)) := by
  have h := (leading_limit A x f hx).norm
  simp only [norm_smul,Real.norm_eq_abs,abs_inv,abs_pow,Nat.abs_cast] at h
  exact h

end
end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

def evalAt (p : Space × ℝ) : Obs T →ₗ[ℂ] ℂ :=
  (LinearMap.proj p).comp (euMap T hr)

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
namespace YMResonance

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

abbrev Word := List (Obs T × YangMills.TestFunction)
def vec (w : Word T) := (T.theory.fields.vector w).val
def transform (s : Sym T) (w : Word T) : Word T :=
  w.map fun z => (T.theory.poincare.onLabels s z.1,T.theory.poincare.onTests s z.2)

lemma transform_vec (hr : T.Reconstructed) (s : Sym T) (w : Word T) :
    T.theory.poincare.onStates s (vec T w) = vec T (transform T s w) := by
  induction w with
  | nil => exact hr.wightman.w2.vacuumInvariant s
  | cons z w ih =>
    unfold vec transform at *
    rw [List.map_cons,FieldSystem.vector,FieldSystem.vector,hr.wightman.w2.fieldCovariance]
    congr 2
    exact Subtype.ext ih

lemma frame_inner (s : Sym T) (u v : T.H.carrier) :
    inner ℂ (T.theory.poincare.onStates s u) (T.theory.poincare.onStates s v) =
      inner ℂ u v := by
  let L : T.H.carrier →ₗᵢ[ℂ] T.H.carrier :=
    ⟨(T.theory.poincare.onStates s).toLinearMap,T.theory.poincare.unitary s⟩
  exact L.inner_map_map _ _

lemma char_axis (μ : Measure Spacetime) (q : Spacetime) (t : ℝ) :
    charFun (μ.map (fun p => inner ℝ p q)) t = charFun μ (t • q) := by
  have hc : Continuous (fun p : Spacetime => inner ℝ p q) :=
    continuous_id.inner continuous_const
  rw [charFun_apply_real,integral_map_of_stronglyMeasurable hc.measurable
    (by exact (by fun_prop : Continuous (fun x : ℝ => Complex.exp (t*x*Complex.I))).stronglyMeasurable),
    charFun_apply]
  simp only [real_inner_smul_right,Complex.ofReal_mul]

end YMResonance
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
namespace YMResonance

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

def reflected (v : Word T) : Word T :=
  v.reverse.map (fun z => (T.theory.adjointLabel z.1,conjugateTest z.2))

include hr in
lemma reflected_inner (v u : Word T) :
    inner ℂ (vec T v) (vec T u) =
      inner ℂ T.theory.fields.vacuum.val (vec T (reflected T v ++ u)) := by
  induction v generalizing u with
  | nil => rfl
  | cons z v ih =>
    let z' := (T.theory.adjointLabel z.1,conjugateTest z.2)
    have h : reflected T (z :: v) ++ u = reflected T v ++ (z' :: u) := by
      simp [reflected,z']
    rw [h,← ih]
    exact hr.wightman.w1.adjoint z.1 z.2 _ _

end YMResonance
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Schwartz
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p : Filter 𝓢(E,ℂ)} (hp : Cauchy p)
abbrev Jet (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℂ

include hp

lemma small (k n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in p ×ˢ p, ∀ x : E, ‖x‖^k * ‖iteratedFDeriv ℝ n u.1 x -
      iteratedFDeriv ℝ n u.2 x‖ < ε := by
  have hh := ((schwartz_withSeminorms ℝ E ℂ).tendsto_nhds _ _).mp
    ((IsUniformAddGroup.cauchy_iff_tendsto p).mp hp).2 (k,n) ε hε
  filter_upwards [hh] with u hu
  rw [sub_zero] at hu
  intro x
  have he := (SchwartzMap.le_seminorm ℝ k n (u.1-u.2) x).trans_lt hu
  change ‖x‖^k * ‖iteratedFDeriv ℝ n ((u.1 : E → ℂ) - (u.2 : E → ℂ)) x‖ < ε at he
  rw [iteratedFDeriv_sub (u.1.smooth n) (u.2.smooth n),Pi.sub_apply] at he
  exact he

lemma at_point (n : ℕ) (x : E) :
    ∃ z, Tendsto (fun u : 𝓢(E,ℂ) => iteratedFDeriv ℝ n u x) p (𝓝 z) := by
  have := hp.1
  apply cauchy_map_iff_exists_tendsto.mp
  rw [IsUniformAddGroup.cauchy_map_iff_tendsto]
  refine ⟨hp.1,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [small hp 0 n hε] with u hu
  simpa only [dist_zero_right,pow_zero,one_mul] using hu x

def limitJet (n : ℕ) (x : E) := (at_point hp n x).choose

lemma point (n : ℕ) (x : E) :
    Tendsto (fun u : 𝓢(E,ℂ) => iteratedFDeriv ℝ n u x) p (𝓝 (limitJet hp n x)) :=
  (at_point hp n x).choose_spec

lemma close (k n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u : 𝓢(E,ℂ) in p, ∀ x : E, ‖x‖^k * ‖iteratedFDeriv ℝ n u x - limitJet hp n x‖ ≤ ε := by
  have := hp.1
  filter_upwards [(small hp k n hε).curry] with u hu
  intro x
  refine le_of_tendsto ((tendsto_const_nhds.sub (point hp n x)).norm.const_mul _) ?_
  filter_upwards [hu] with v hv using (hv x).le

lemma uniform (n : ℕ) :
    TendstoUniformly (fun u : 𝓢(E,ℂ) => iteratedFDeriv ℝ n u) (limitJet hp n) p := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [close hp 0 n (half_pos hε)] with u hu
  intro x
  rw [dist_comm,dist_eq_norm]
  simpa only [pow_zero,one_mul] using (hu x).trans_lt (half_lt_self hε)

end Schwartz
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Schwartz
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p : Filter 𝓢(E,ℂ)} (hp : Cauchy p)
include hp

def limitFun (x : E) := continuousMultilinearCurryFin0 ℝ E ℂ (limitJet hp 0 x)

lemma diff (n : ℕ) (x : E) : HasFDerivAt (limitJet hp n)
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) ℂ (limitJet hp (n+1) x)) x := by
  let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) ℂ
  have := hp.1
  have h := L.isometry.uniformContinuous.comp_tendstoUniformly (uniform hp (n+1))
  have hd (u : 𝓢(E,ℂ)) (y : E) : HasFDerivAt (iteratedFDeriv ℝ n u)
      ((L ∘ iteratedFDeriv ℝ (n+1) u) y) y := by
    have hu := (u.smooth ⊤).differentiable_iteratedFDeriv (m := n) (mod_cast ENat.natCast_lt_top n)
    rw [iteratedFDeriv_succ_eq_comp_left,comp_apply,comp_apply]
    change HasFDerivAt _ (L (L.symm _)) _
    rw [L.apply_symm_apply]
    exact (hu y).hasFDerivAt
  exact hasFDerivAt_of_tendstoUniformly h hd (point hp n) x

lemma limit_repr (n : ℕ) : iteratedFDeriv ℝ n (limitFun hp) = limitJet hp n := by
  induction n with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp]
    funext x
    exact (continuousMultilinearCurryFin0 ℝ E ℂ).symm_apply_apply _
  | succ n ih =>
    rw [iteratedFDeriv_succ_eq_comp_left,ih]
    funext x
    rw [comp_apply,(diff hp n x).fderiv]
    exact LinearIsometryEquiv.symm_apply_apply _ _

lemma limit_smooth : ContDiff ℝ ∞ (limitFun hp) := by
  apply contDiff_of_differentiable_iteratedFDeriv
  intro n _
  rw [limit_repr]
  exact fun x => (diff hp n x).differentiableAt

lemma limit_decay (k n : ℕ) :
    ∃ B, ∀ x : E, ‖x‖^k * ‖iteratedFDeriv ℝ n (limitFun hp) x‖ ≤ B := by
  have := hp.1
  obtain ⟨u,hu⟩ := (close hp k n zero_lt_one).exists
  obtain ⟨A,_,ha⟩ := u.decay k n
  refine ⟨A+1,fun x => ?_⟩
  rw [limit_repr]
  have h := norm_le_norm_add_norm_sub' (limitJet hp n x) (iteratedFDeriv ℝ n u x)
  rw [norm_sub_rev] at h
  have hi := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ‖x‖^k)
  linarith only [hi,hu x,ha x]

def limit : 𝓢(E,ℂ) := ⟨limitFun hp,limit_smooth hp,limit_decay hp⟩

lemma converge : Tendsto id p (𝓝 (limit hp)) := by
  rw [(schwartz_withSeminorms ℝ E ℂ).tendsto_nhds]
  rintro ⟨k,n⟩ ε hε
  filter_upwards [close hp k n (half_pos hε)] with u hu
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n _ (half_pos hε).le ?_)
    (half_lt_self hε)
  intro x
  change ‖x‖^k * ‖iteratedFDeriv ℝ n ((u : E → ℂ) - ((limit hp) : E → ℂ)) x‖ ≤ ε/2
  rw [iteratedFDeriv_sub (u.smooth n) ((limit hp).smooth n),Pi.sub_apply]
  change ‖x‖^k * ‖iteratedFDeriv ℝ n u x - iteratedFDeriv ℝ n (limitFun hp) x‖ ≤ ε/2
  rw [limit_repr]
  exact hu x

omit hp in
theorem complete (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    CompleteSpace 𝓢(F,ℂ) := by
  constructor
  intro p h
  exact ⟨limit h,by simpa only [Tendsto,map_id] using converge h⟩

omit hp in
theorem baire (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    BaireSpace 𝓢(F,ℂ) := by
  have := complete F
  have := IsUniformAddGroup.uniformity_countably_generated (α := 𝓢(F,ℂ))
  infer_instance

end Schwartz
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Schwartz
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [HasContDiffBump E]

def cap (E : Type) [NormedAddCommGroup E] : ContDiffBump (0:E) :=
  ⟨1,2,zero_lt_one,one_lt_two⟩

abbrev scaling (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (R : ℝ) :=
  R⁻¹ • ContinuousLinearMap.id ℝ E

def cut (R : ℝ) : E → ℝ := (cap E) ∘ scaling E R

omit [FiniteDimensional ℝ E] in
lemma cut_smooth (R : ℝ) : ContDiff ℝ ∞ (cut (E := E) R) :=
  (cap E).contDiff.comp (scaling E R).contDiff

omit [FiniteDimensional ℝ E] in
lemma cut_one {R : ℝ} {x : E} (h : ‖x‖ < R) : cut R x = 1 := by
  have hp := (norm_nonneg _).trans_lt h
  apply (cap E).one_of_mem_closedBall
  change dist (R⁻¹ • x) 0 ≤ 1
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp,mul_one]
  exact h.le

lemma cut_compact {R : ℝ} (h : 0 < R) : HasCompactSupport (cut (E := E) R) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:E) (2*R))
  intro x hx
  apply (cap E).zero_of_le_dist
  rw [mem_closedBall,dist_zero_right,not_le] at hx
  change 2 ≤ dist (R⁻¹ • x) 0
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),
    le_inv_mul_iff₀ h,mul_comm]
  exact hx.le

def coef (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [HasContDiffBump E] (i : ℕ) :=
  SchwartzMap.seminorm ℝ 0 i ((cap E).hasCompactSupport.toSchwartzMap (cap E).contDiff)

lemma coef_pos (i : ℕ) : 0 ≤ coef E i := by unfold coef; exact apply_nonneg _ _

lemma cut_bound (i : ℕ) (x : E) {R : ℝ} (h : 1 ≤ R) :
    ‖iteratedFDeriv ℝ i (cut R) x‖ ≤ coef E i := by
  have he : ‖scaling E R‖ ≤ 1 := by
    refine (norm_smul_le R⁻¹ (ContinuousLinearMap.id ℝ E)).trans ?_
    refine mul_le_one₀ ?_ (norm_nonneg _) ContinuousLinearMap.norm_id_le
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (by linarith : 0 < R))]
    exact inv_le_one_of_one_le₀ h
  rw [cut,(scaling E R).iteratedFDeriv_comp_right ((cap E).contDiff (n := i)) x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) he)).trans ?_
  exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ
    ((cap E).hasCompactSupport.toSchwartzMap (cap E).contDiff) i _

lemma diff_bound (i : ℕ) (x : E) {R : ℝ} (h : 1 ≤ R) :
    ‖iteratedFDeriv ℝ i (fun y => cut R y - 1) x‖ ≤ coef E i + 1 := by
  change ‖iteratedFDeriv ℝ i (cut R - (fun _ : E => (1:ℝ))) x‖ ≤ _
  rw [iteratedFDeriv_sub (by exact (cut_smooth R).of_le (mod_cast (le_top : (i : ℕ∞) ≤ ⊤)))
    contDiff_const,Pi.sub_apply]
  refine (norm_sub_le _ _).trans (add_le_add (cut_bound i x h) ?_)
  by_cases hi : i = 0
  · rw [hi,norm_iteratedFDeriv_zero,norm_one]
  · simp [iteratedFDeriv_const_of_ne hi]
end Schwartz
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Schwartz
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [HasContDiffBump E]

def clip (f : 𝓢(E,ℂ)) (R : ℝ) : 𝓢(E,ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (cut R) f

lemma clip_fn (f : 𝓢(E,ℂ)) {R : ℝ} (h : 0 < R) :
    (clip f R : E → ℂ) = (cut (E := E) R) • (f : E → ℂ) :=
  SchwartzMap.smulLeftCLM_apply
    ((cut_compact (E := E) h).toSchwartzMap (cut_smooth R)).hasTemperateGrowth f

lemma clip_small (f : 𝓢(E,ℂ)) {R : ℝ} (h : 0 < R) :
    HasCompactSupport (clip f R : E → ℂ) := by
  rw [clip_fn f h]
  exact (cut_compact h).smul_right

lemma clip_diff (f : 𝓢(E,ℂ)) {R : ℝ} (h : 0 < R) :
    ⇑(clip f R - f) = fun x => (cut R x - 1) • f x := by
  funext x
  change (clip f R : E → ℂ) x - f x = _
  rw [clip_fn f h,sub_smul,one_smul]
  rfl

lemma clip_bound (f : 𝓢(E,ℂ)) (k n : ℕ) {R : ℝ} (h : 1 ≤ R) (x : E) :
    ‖x‖^k * ‖iteratedFDeriv ℝ n (⇑(clip f R - f)) x‖ ≤
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*(coef E i + 1)*
        (SchwartzMap.seminorm ℝ k (n-i) f) := by
  rw [clip_diff f (zero_lt_one.trans_le h)]
  have he := norm_iteratedFDeriv_smul_le
    ((cut_smooth (E := E) R).sub (contDiff_const (c := (1:ℝ)))) (f.smooth ⊤)
    x (n := n) (mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (diff_bound i x h) (by positivity))
    (SchwartzMap.le_seminorm ℝ k (n-i) f x) (by positivity)
    (mul_nonneg (by positivity) (add_nonneg (coef_pos _) zero_le_one))

lemma clip_zero (f : 𝓢(E,ℂ)) (n : ℕ) {R : ℝ} {x : E} (hx : ‖x‖ < R) :
    iteratedFDeriv ℝ n (⇑(clip f R - f)) x = 0 := by
  rw [clip_diff f ((norm_nonneg _).trans_lt hx)]
  have he : (fun y => (cut R y - 1) • f y) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    simp only [cut_one (show ‖y‖ < R from hy),sub_self,zero_smul]
  rw [(he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply]

theorem clip_tendsto (f : 𝓢(E,ℂ)) : Tendsto (clip f) atTop (𝓝 f) := by
  rw [(schwartz_withSeminorms ℝ E ℂ).tendsto_nhds]
  rintro ⟨k,n⟩ ε hε
  let B := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*(coef E i + 1)*
        (SchwartzMap.seminorm ℝ (k+1) (n-i) f)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (B/(ε/2))] with R hR hb
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n _ (half_pos hε).le ?_)
    (half_lt_self hε)
  intro x
  rcases lt_or_ge ‖x‖ R with hx|hx
  · rw [clip_zero _ _ hx,norm_zero,mul_zero]
    exact (half_pos hε).le
  have hh := clip_bound f (k+1) n hR x
  rw [pow_succ',mul_assoc] at hh
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le (hR.trans hx))
  exact hh.trans ((div_le_iff₀ (half_pos hε)).mp (hb.trans hx))

end Schwartz
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Schwartz
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [HasContDiffBump E]

def mask (f : 𝓢(E,ℂ)) (x : E) (r : ℝ) (hr : 0 < r) : 𝓢(E,ℂ) :=
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  (b.hasCompactSupport.smul_right (f' := (f : E → ℂ))).toSchwartzMap
    (b.contDiff.smul (f.smooth ⊤))

lemma mask_supp (f : 𝓢(E,ℂ)) (x : E) {r : ℝ} (hr : 0 < r) :
    tsupport (mask f x r hr : E → ℂ) ⊆ closedBall x r := by
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  change tsupport ((b : E → ℝ) • (f : E → ℂ)) ⊆ closedBall x b.rOut
  rw [← b.tsupport_eq]
  exact tsupport_smul_subset_left b f

lemma mask_rest (f : 𝓢(E,ℂ)) (x : E) {r : ℝ} (hr : 0 < r) :
    tsupport (⇑(f - mask f x r hr)) ⊆ tsupport f \ ball x (r/2) := by
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  intro y hy
  constructor
  · by_contra hn
    refine absurd hy ?_
    rw [notMem_tsupport_iff_eventuallyEq] at hn
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [hn] with z hz
    change f z = 0 at hz
    change f z - b z • f z = 0
    rw [hz,smul_zero,sub_zero]
  · intro hn
    refine absurd hy ?_
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [isOpen_ball.mem_nhds hn] with z hz
    change f z - b z • f z = 0
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hz),one_smul,sub_self]

lemma split_finite {r : ℝ} (hr : 0 < r) {P : 𝓢(E,ℂ) → Prop} (h0 : P 0)
    (hp : ∀ a b, P a → P b → P (a+b))
    (h : ∀ (x : E) (a : 𝓢(E,ℂ)), tsupport a ⊆ closedBall x r → P a)
    (s : Finset E) (f : 𝓢(E,ℂ)) (hf : tsupport f ⊆ ⋃ x ∈ s, ball x (r/2)) : P f := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have he : f = 0 := by
      ext x
      exact image_eq_zero_of_notMem_tsupport (by intro hx; have := hf (show x ∈ tsupport f from hx);simp at this)
    rw [he];exact h0
  | @insert x s _ ih =>
    have ht := h x _ (mask_supp f x hr)
    have hu : P (f - mask f x r hr) := by
      apply ih
      intro y hy
      obtain ⟨hy',hn⟩ := mask_rest f x hr hy
      obtain ⟨z,hz,hzy⟩ := mem_iUnion₂.mp (hf hy')
      rcases Finset.mem_insert.mp hz with he|hs
      · subst z; contradiction
      exact mem_iUnion₂.mpr ⟨z,hs,hzy⟩
    simpa only [add_sub_cancel] using hp _ _ ht hu

theorem local_to_global {r : ℝ} (hr : 0 < r) {P : 𝓢(E,ℂ) → Prop} (h0 : P 0)
    (hp : ∀ a b, P a → P b → P (a+b)) (hc : IsClosed {a | P a})
    (h : ∀ (x : E) (a : 𝓢(E,ℂ)), tsupport a ⊆ closedBall x r → P a)
    (f : 𝓢(E,ℂ)) : P f := by
  apply hc.mem_of_tendsto (clip_tendsto f)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have hh : IsCompact (tsupport (clip f R)) := clip_small f hR
  obtain ⟨s,hs⟩ := hh.elim_finite_subcover (fun x : E => ball x (r/2)) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (half_pos hr)⟩)
  exact split_finite hr h0 hp h s _ hs
end Schwartz
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Schwartz
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def shift (f : 𝓢(E,ℂ)) (a : E) := SchwartzMap.compSubConstCLM ℂ a f

lemma shift_apply (f : 𝓢(E,ℂ)) (a x : E) : shift f a x = f (x-a) := rfl

lemma shift_diff (f : 𝓢(E,ℂ)) (n : ℕ) (a x : E) :
    iteratedFDeriv ℝ n (⇑(shift f a)) x = iteratedFDeriv ℝ n f (x-a) :=
  iteratedFDeriv_comp_sub n a x

def maxCoef (f : 𝓢(E,ℂ)) (k n : ℕ) : ℝ :=
  (2:ℝ)^k * ((Finset.Iic (k,n)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f

lemma translate_estimate (f : 𝓢(E,ℂ)) (k n : ℕ) (x y : E) (M : ℝ) (hy : dist x y ≤ M) :
    ‖x‖^k * ‖iteratedFDeriv ℝ n f y‖ ≤ (1+M)^k * maxCoef f k n := by
  have hm := dist_nonneg.trans hy
  have h : ‖x‖ ≤ (1+M)*(1+‖y‖) := by
    rw [dist_eq_norm] at hy
    linarith [norm_le_norm_add_norm_sub' x y,mul_nonneg hm (norm_nonneg y)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h k)
    (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,n)) le_rfl le_rfl f y) (by positivity)

lemma maxCoef_pos (f : 𝓢(E,ℂ)) (k n : ℕ) : 0 ≤ maxCoef f k n :=
  by unfold maxCoef; exact mul_nonneg (by positivity) (apply_nonneg _ _)

lemma shift_growth (f : 𝓢(E,ℂ)) (k n : ℕ) (a : E) :
    SchwartzMap.seminorm ℝ k n (shift f a) ≤ (1+‖a‖)^k * maxCoef f k n := by
  have := maxCoef_pos f k n
  apply SchwartzMap.seminorm_le_bound ℝ _ _ _ (by positivity)
  intro x
  rw [shift_diff]
  exact translate_estimate f k n x (x-a) _ (by simp)

lemma lip (f : 𝓢(E,ℂ)) (k n : ℕ) {M : ℝ} {a b : E} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    SchwartzMap.seminorm ℝ k n (shift f a - shift f b) ≤
      ((1+M)^k * maxCoef f k (n+1)) * ‖a-b‖ := by
  have hm := (norm_nonneg _).trans ha
  have := maxCoef_pos f k (n+1)
  apply SchwartzMap.seminorm_le_bound ℝ _ _ _ (by positivity)
  intro x
  change ‖x‖^k * ‖iteratedFDeriv ℝ n ((shift f a : E → ℂ) - (shift f b : E → ℂ)) x‖ ≤ _
  rw [iteratedFDeriv_sub ((shift f a).smooth n) ((shift f b).smooth n),
    Pi.sub_apply,shift_diff,shift_diff]
  rcases (show 0 ≤ ‖x‖ ^ k by positivity).eq_or_lt with he|hx
  · rw [← he,zero_mul]; positivity
  let g := iteratedFDeriv ℝ n f
  let C := (1+M)^k * maxCoef f k (n+1)
  have hc : ∀ y ∈ closedBall x M, ‖fderiv ℝ g y‖ ≤ C / ‖x‖^k := by
    intro y hy
    rw [le_div_iff₀' hx]
    unfold g
    rw [norm_fderiv_iteratedFDeriv]
    exact translate_estimate f k _ x y M (by rw [dist_comm]; exact hy)
  have hd := (f.smooth ⊤).differentiable_iteratedFDeriv (m := n) (mod_cast ENat.natCast_lt_top n)
  have h := (convex_closedBall x M).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun y _ => hd y) hc
    (show x-b ∈ closedBall x M by simpa [mem_closedBall,dist_eq_norm] using hb)
    (show x-a ∈ closedBall x M by simpa [mem_closedBall,dist_eq_norm] using ha)
  rw [show x-a-(x-b) = -(a-b) by abel,norm_neg,div_mul_eq_mul_div] at h
  exact (le_div_iff₀' hx).mp h

theorem shift_cont (f : 𝓢(E,ℂ)) : Continuous (shift f) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  rw [ContinuousAt,(schwartz_withSeminorms ℝ E ℂ).tendsto_nhds]
  rintro ⟨k,n⟩ ε hε
  let C := (1+(‖b‖+1))^k * maxCoef f k (n+1)
  have hc : Continuous (fun a : E => C * ‖a-b‖) :=
    continuous_const.mul (continuous_id.sub continuous_const).norm
  have he : C * ‖b-b‖ < ε := by simpa using hε
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds he),
    continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖b‖ < ‖b‖+1 by linarith))]
    with a ha hu
  exact (lip f k n (show ‖a‖ < ‖b‖+1 from hu).le (by linarith : ‖b‖ ≤ ‖b‖+1)).trans_lt ha
end Schwartz
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
abbrev SFun := YangMills.TestFunction
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

abbrev domain := T.theory.fields.domain

def act : Word T → Module.End ℂ (domain T)
  | [] => LinearMap.id
  | z :: w => (T.theory.fields.field z.1 z.2).comp (act w)

lemma act_append (v w : Word T) (x : domain T) :
    act T (v ++ w) x = act T v (act T w x) := by
  induction v with
  | nil => rfl
  | cons z v ih => simp only [List.cons_append,act,LinearMap.comp_apply,ih]

lemma act_vac (w : Word T) :
    act T w T.theory.fields.vacuum = T.theory.fields.vector w := by
  induction w with
  | nil => rfl
  | cons z w ih => simp only [act,FieldSystem.vector,LinearMap.comp_apply,ih]

lemma vec_act (v w : Word T) :
    vec T (v ++ w) = (act T v (T.theory.fields.vector w)).val := by
  rw [vec,← act_vac,act_append,act_vac]

include hr in
lemma move_left (w : Word T) (x y : domain T) :
    inner ℂ x.val (act T w y).val = inner ℂ (act T (reflected T w) x).val y.val := by
  induction w generalizing x with
  | nil => rfl
  | cons z w ih =>
    let z' := (T.theory.adjointLabel z.1,conjugateTest z.2)
    have he : reflected T (z :: w) = reflected T w ++ [z'] := by simp [reflected,z']
    rw [he,act_append,← ih,← inner_conj_symm x.val (act T (z::w) y).val,
      ← inner_conj_symm (act T [z'] x).val (act T w y).val]
    exact congrArg (starRingEnd ℂ) (hr.wightman.w1.adjoint z.1 z.2 (act T w y) x)

def slot (v : Word T) (l : Obs T) (x : domain T) : SFun →ₗ[ℂ] T.H.carrier where
  toFun f := (act T v (T.theory.fields.field l f x)).val
  map_add' f g := by simp only [map_add,LinearMap.add_apply,Submodule.coe_add]
  map_smul' c f := by simp only [map_smul,LinearMap.smul_apply,Submodule.coe_smul,
    RingHom.id_apply]

lemma slot_vec (v : Word T) (l : Obs T) (w : Word T) (f : SFun) :
    slot T v l (T.theory.fields.vector w) f = vec T (v ++ (l,f)::w) := by
  rw [vec_act]
  rfl

include hr

lemma slot_weak (v : Word T) (l : Obs T) (x y : domain T) :
    Continuous (fun f => inner ℂ y.val (slot T v l x f)) := by
  have he (f : SFun) : inner ℂ y.val (slot T v l x f) =
      inner ℂ (act T (reflected T v) y).val (T.theory.fields.field l f x).val :=
    move_left T hr v y _
  simp_rw [he]
  exact continuous_const.inner (hr.wightman.w1.domain.tempered l x)

lemma slot_closed (v : Word T) (l : Obs T) (x : domain T) (r : ℝ) (hr' : 0 ≤ r) :
    IsClosed {f | ‖slot T v l x f‖ ≤ r} := by
  let L := slot T v l x
  have he : {f | ‖L f‖ ≤ r} = ⋂ y : domain T, {f | ‖inner ℂ y.val (L f)‖ ≤ ‖y.val‖*r} := by
    ext f
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · exact fun h y => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    intro h
    have hh := h (act T v (T.theory.fields.field l f x))
    change ‖inner ℂ (L f) (L f)‖ ≤ ‖L f‖ * r at hh
    rw [inner_self_eq_norm_sq_to_K, norm_pow,RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _),sq] at hh
    rcases (norm_nonneg (L f)).eq_or_lt with hz|hz
    · exact hz.symm.le.trans hr'
    exact le_of_mul_le_mul_left hh hz
  change IsClosed {f | ‖L f‖ ≤ r}
  rw [he]
  exact isClosed_iInter (fun y => isClosed_le (slot_weak T hr v l x y).norm continuous_const)
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
lemma from_balls {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (L : SFun →ₗ[ℂ] H) (h : ∀ r : ℝ, 0 ≤ r → IsClosed {f | ‖L f‖ ≤ r}) : Continuous L := by
  have : BaireSpace SFun := Schwartz.baire Spacetime
  have hc : ⋃ n : ℕ, {f | ‖L f‖ ≤ (n:ℝ)} = univ := by
    refine eq_univ_of_forall (fun f => ?_)
    obtain ⟨n,hn⟩ := exists_nat_ge ‖L f‖
    exact mem_iUnion.mpr ⟨n,hn⟩
  obtain ⟨n,a,ha⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n : ℕ => h n (Nat.cast_nonneg _)) hc
  have ha' : ‖L a‖ ≤ (n:ℝ) := show a ∈ {f | ‖L f‖ ≤ (n:ℝ)} from interior_subset ha
  have hU : ∀ᶠ f in 𝓝 (0:SFun), ‖L f‖ ≤ 2*n := by
    have hh : Tendsto (fun f : SFun => f+a) (𝓝 0) (𝓝 a) := by
      simpa only [zero_add] using (show Continuous (fun f : SFun => f+a) by fun_prop).tendsto 0
    filter_upwards [hh.eventually (mem_interior_iff_mem_nhds.mp ha)] with f hf
    have ht : ‖L (f+a)‖ ≤ (n:ℝ) := hf
    rw [map_add] at ht
    have hd := norm_sub_le (L f + L a) (L a)
    rw [add_sub_cancel_right] at hd
    linarith
  apply continuous_of_continuousAt_zero L
  rw [ContinuousAt,map_zero,Metric.tendsto_nhds]
  intro ε hε
  let c : ℝ := (2*n+1)/ε
  have hp : 0 < c := by unfold c;positivity
  have ht : Tendsto (fun f : SFun => (c:ℂ) • f) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using (show Continuous (fun f : SFun => (c:ℂ) • f) by fun_prop).tendsto 0
  filter_upwards [ht.eventually hU] with f hf
  rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at hf
  rw [dist_zero_right]
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [show c * ε = 2*n+1 from div_mul_cancel₀ _ hε.ne']
  linarith

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

include hr
lemma slot_cont (v : Word T) (l : Obs T) (x : domain T) :
    Continuous (slot T v l x) :=
  from_balls _ (slot_closed T hr v l x)

theorem local_slot (v w : Word T) (l : Obs T) (u : T.H.carrier) {r : ℝ} (hr' : 0 < r)
    (h : ∀ y : Spacetime, ∀ f : SFun, tsupport f ⊆ closedBall y r →
      inner ℂ u (vec T (v ++ (l,f)::w)) = 0)
    (f : SFun) : inner ℂ u (vec T (v ++ (l,f)::w)) = 0 := by
  simp only [← slot_vec] at h ⊢
  let L := slot T v l (T.theory.fields.vector w)
  refine Schwartz.local_to_global (P := fun f => inner ℂ u (L f) = 0) hr'
    (by simp) (fun a b ha hb => ?_) ?_ h f
  · rw [map_add,inner_add_right,ha,hb,add_zero]
  · exact isClosed_eq (continuous_const.inner (slot_cont T hr v l _)) continuous_const
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Upper
open Complex

def H := {z : ℂ | 0 < z.im}
def D := {z : ℂ | 0 ≤ z.im}

lemma openH : IsOpen H := isOpen_lt continuous_const continuous_im
lemma closedD : IsClosed D := isClosed_le continuous_const continuous_im
lemma subsetD : H ⊆ D := fun z h => le_of_lt (show 0 < z.im from h)
lemma clD : closure H ⊆ D := closure_minimal subsetD closedD
lemma connH : IsPreconnected H :=
  (convex_halfSpace_gt imCLM.toLinearMap.isLinear 0).isPreconnected

structure Nice (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F H
  cont : ContinuousOn F D
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ D, ‖F z‖ ≤ B

variable {F G : ℂ → ℂ}

lemma Nice.sub (hf : Nice F) (hg : Nice G) : Nice (fun z => F z - G z) := by
  obtain ⟨A,ha,hA⟩ := hf.bound
  obtain ⟨B,hb,hB⟩ := hg.bound
  exact ⟨hf.diff.sub hg.diff,hf.cont.sub hg.cont,A+B,by positivity,
    fun z hz => (norm_sub_le _ _).trans (add_le_add (hA z hz) (hB z hz))⟩

lemma Nice.add (hf : Nice F) (hg : Nice G) : Nice (fun z => F z + G z) := by
  obtain ⟨A,ha,hA⟩ := hf.bound
  obtain ⟨B,hb,hB⟩ := hg.bound
  exact ⟨hf.diff.add hg.diff,hf.cont.add hg.cont,A+B,by positivity,
    fun z hz => (norm_add_le _ _).trans (add_le_add (hA z hz) (hB z hz))⟩

lemma Nice.mul (hf : Nice F) (hg : Nice G) : Nice (fun z => F z * G z) := by
  obtain ⟨A,ha,hA⟩ := hf.bound
  obtain ⟨B,hb,hB⟩ := hg.bound
  refine ⟨hf.diff.mul hg.diff,hf.cont.mul hg.cont,A*B,by positivity,fun z hz => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hA z hz) (hB z hz) (norm_nonneg _) ha

lemma fixed (a : ℂ) : Nice (fun _ => a) :=
  ⟨differentiableOn_const _,continuousOn_const,‖a‖,norm_nonneg _,fun _ _ => le_rfl⟩

lemma Nice.pow (hf : Nice F) (n : ℕ) : Nice (fun z => F z ^n) := by
  induction n with
  | zero => simpa only [pow_zero] using fixed 1
  | succ n ih => simp only [pow_succ];exact ih.mul hf

def pole (r : ℝ) (z : ℂ) := z + (r:ℂ)*I

lemma pole_bound (r : ℝ) (z : ℂ) (hz : z ∈ D) : r ≤ ‖pole r z‖ := by
  refine le_trans ?_ (im_le_norm _)
  rw [pole,add_im,mul_I_im,ofReal_re]
  exact le_add_of_nonneg_left hz

lemma pole_ne {r : ℝ} (hr : 0 < r) (z : ℂ) (hz : z ∈ D) : pole r z ≠ 0 :=
  norm_pos_iff.mp (hr.trans_le (pole_bound r z hz))

def damp (r : ℝ) (z : ℂ) := (r:ℂ) / pole r z

lemma damp_le {r : ℝ} (hr : 0 < r) (z : ℂ) (hz : z ∈ D) : ‖damp r z‖ ≤ 1 := by
  rw [damp,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hr]
  exact (div_le_one (hr.trans_le (pole_bound r z hz))).mpr (pole_bound r z hz)

lemma damp_nice {r : ℝ} (hr : 0 < r) : Nice (damp r) := by
  have hd : Differentiable ℂ (pole r) := by unfold pole;fun_prop
  exact ⟨(differentiableOn_const _).div hd.differentiableOn
    (fun z hz => pole_ne hr z (subsetD hz)),
    continuousOn_const.div hd.continuous.continuousOn (pole_ne hr),1,zero_le_one,damp_le hr⟩

end Upper
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Upper
open Complex

lemma toReal {z : ℂ} (h : z.im = 0) : (z.re : ℂ) = z := by
  simpa only [h,ofReal_zero,zero_mul,add_zero] using re_add_im z

lemma real_mem (x : ℝ) : (x:ℂ) ∈ D := by change 0 ≤ (x:ℂ).im; simp

lemma norm_pole {r : ℝ} (hr : 0 < r) (z : ℂ) : ‖z‖ ≤ ‖pole r z‖ + r := by
  have he := norm_sub_le (pole r z) ((r:ℂ)*I)
  simpa only [pole,add_sub_cancel_right,norm_mul,norm_I,mul_one,norm_real,
    Real.norm_eq_abs,abs_of_pos hr] using he

lemma pole_up {r : ℝ} (hr : 0 < r) (z : ℂ) : ‖pole r z‖ ≤ ‖z‖ + r := by
  simpa only [pole,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hr] using
    norm_add_le z ((r:ℂ)*I)

/-- A factor of two suffices for uniform convergence. The factor
comes from one explicit damping pole below the real axis. -/
theorem maximum {F : ℂ → ℂ} (hf : Nice F) {B : ℝ} (hb : 0 < B)
    (h : ∀ t : ℝ, ‖F t‖ ≤ B) (z : ℂ) (hz : z ∈ D) : ‖F z‖ ≤ 2*B := by
  rcases (show 0 ≤ z.im from hz).eq_or_lt with he|he
  · have hh := h z.re
    rw [toReal he.symm] at hh
    linarith
  obtain ⟨A,hA,hfA⟩ := hf.bound
  let r := ‖z‖+1
  have hr : 0 < r := by unfold r; positivity
  let R := r + A*r/B
  let U := H ∩ ball (0:ℂ) R
  let G := fun w => F w * damp r w
  have hg : Nice G := hf.mul (damp_nice hr)
  have hc : closure U ⊆ D := (closure_mono inter_subset_left).trans clD
  have hd : DiffContOnCl ℂ G U := ⟨hg.diff.mono inter_subset_left,hg.cont.mono hc⟩
  have hu : z ∈ closure U := by
    refine subset_closure ⟨he,?_⟩
    rw [mem_ball,dist_zero_right]
    exact lt_of_lt_of_le (by unfold r;linarith : ‖z‖ < r) (le_add_of_nonneg_right (by positivity))
  have hs : ∀ w ∈ frontier U, ‖G w‖ ≤ B := by
    intro w hw
    have hw' := hc (frontier_subset_closure hw)
    unfold G
    rw [norm_mul]
    rcases frontier_inter_subset H (ball (0:ℂ) R) hw with h₁|h₂
    · have h0 : 0 = w.im := frontier_lt_subset_eq continuous_const continuous_im h₁.1
      have hh := h w.re
      rw [toReal h0.symm] at hh
      exact (mul_le_of_le_one_right (norm_nonneg _) (damp_le hr w hw')).trans hh
    have hR : ‖w‖ = R := by simpa [mem_sphere] using frontier_ball_subset_sphere h₂.2
    have hlow : A*r/B ≤ ‖pole r w‖ := by
      unfold R at hR
      linarith only [norm_pole hr w,hR]
    rw [damp,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hr,← mul_div_assoc,
      div_le_iff₀ (hr.trans_le (pole_bound r w hw'))]
    exact (mul_le_mul_of_nonneg_right (hfA w hw') hr.le).trans
      ((div_le_iff₀ hb).mp hlow |>.trans_eq (mul_comm _ _))
  have hm := norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset inter_subset_right)
    hd hs hu
  rw [show G z = F z * damp r z from rfl,norm_mul,damp,norm_div,norm_real,
    Real.norm_eq_abs,abs_of_pos hr,← mul_div_assoc,div_le_iff₀ (hr.trans_le (pole_bound r z hz))] at hm
  have hu' : ‖pole r z‖ ≤ 2*r := (pole_up hr z).trans (by unfold r;linarith)
  apply le_of_mul_le_mul_right _ hr
  linarith only [hm,mul_le_mul_of_nonneg_left hu' hb.le]

end Upper
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Upper
open Complex

def probe (r : ℝ) (z : ℂ) := 2 * damp r z ^ 2

lemma probe_nice {r : ℝ} (hr : 0 < r) : Nice (probe r) :=
  (fixed 2).mul ((damp_nice hr).pow 2)

lemma pole_sq (r t : ℝ) : ‖pole r t‖^2 = t^2 + r^2 := by
  rw [Complex.sq_norm,normSq_apply];simp [pole,pow_two]

lemma probe_off {r t : ℝ} (hr : 0 < r) (ht : r ≤ |t|) :
    ‖probe r t‖ ≤ 1 := by
  rw [probe,norm_mul,norm_ofNat,norm_pow,damp,norm_div,norm_real,Real.norm_eq_abs,
    abs_of_pos hr,div_pow,pole_sq,← mul_div_assoc,div_le_one (by positivity)]
  have he := pow_le_pow_left₀ hr.le ht 2
  rw [sq_abs] at he
  linarith

lemma probe_near {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z : ℂ in 𝓝 0, 1 < ‖probe r z‖ := by
  have hp : pole r 0 ≠ 0 := pole_ne hr _ (by change 0 ≤ (0:ℂ).im; simp)
  have hc : ContinuousAt (fun z => ‖probe r z‖) 0 := by
    have hh : Continuous (pole r) := by unfold pole;fun_prop
    exact (continuousAt_const.mul ((continuousAt_const.div hh.continuousAt hp).pow 2)).norm
  have he : 1 < ‖probe r 0‖ := by
    rw [probe,norm_mul,norm_ofNat,norm_pow,damp,norm_div,norm_real,Real.norm_eq_abs,
      abs_of_pos hr,pole,zero_add,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,
      abs_of_pos hr,div_self hr.ne']
    norm_num
  exact hc.eventually (lt_mem_nhds he)

lemma approach (t : ℝ) :
    Tendsto (fun u : ℝ => (t:ℂ) + (u:ℂ)*I) (𝓝[>] 0) (𝓝[H] (t:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Continuous (fun u : ℝ => (t:ℂ) + (u:ℂ)*I) := by fun_prop
    simpa only [ofReal_zero,zero_mul,add_zero] using (h.continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto
  filter_upwards [self_mem_nhdsWithin] with u hu
  change 0 < ((t:ℂ)+(u:ℂ)*I).im
  simpa only [add_im,ofReal_im,mul_I_im,ofReal_re,zero_add] using (show 0 < u from hu)

theorem unique {F : ℂ → ℂ} (hf : Nice F) {r : ℝ} (hr : 0 < r)
    (h : ∀ t : ℝ, |t| < r → F t = 0) (t : ℝ) : F t = 0 := by
  obtain ⟨B,hB,hb⟩ := hf.bound
  have hlim (z : ℂ) (hz : z ∈ H) (h1 : 1 < ‖probe r z‖) : F z = 0 := by
    have ht (n : ℕ) : ‖F z‖ * ‖probe r z‖^n ≤ 2*(B+1) := by
      have hh := hf.mul ((probe_nice hr).pow n)
      rw [← norm_pow,← norm_mul]
      refine maximum hh (by positivity) ?_ z (subsetD hz)
      intro u
      rw [norm_mul,norm_pow]
      rcases lt_or_ge |u| r with hu|hu
      · rw [h u hu,norm_zero,zero_mul]; positivity
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (probe_off hr hu))).trans
        ((hb _ (real_mem u)).trans (by linarith))
    by_contra hn
    obtain ⟨n,hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt h1).eventually
      (eventually_gt_atTop (2*(B+1)/‖F z‖)) |>.exists
    exact (ht n).not_gt ((div_lt_iff₀' (norm_pos_iff.mpr hn)).mp hk)
  obtain ⟨U,hU,ho,h0⟩ := _root_.mem_nhds_iff.mp (probe_near hr)
  have he : Tendsto (fun u : ℝ => (0:ℂ)+(u:ℂ)*I) (𝓝[>] 0) (𝓝[H] 0) := by
    simpa only [ofReal_zero] using approach 0
  obtain ⟨u,hu,hu'⟩ := ((he.eventually self_mem_nhdsWithin).and
    ((he.mono_right nhdsWithin_le_nhds).eventually (ho.mem_nhds h0))).exists
  have heq : EqOn F 0 H := by
    refine (hf.diff.analyticOnNhd openH).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const connH hu ?_
    filter_upwards [openH.mem_nhds hu,ho.mem_nhds hu'] with z hz hz'
    exact hlim z hz (hU hz')
  have ht := (hf.cont (t:ℂ) (real_mem t)).mono subsetD
  have hl := ht.tendsto.comp (approach t)
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr' (by
    filter_upwards [(approach t).eventually self_mem_nhdsWithin] with x hx using (heq hx).symm))

end Upper
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Upper
open Complex

def wave (z : ℂ) (x : ℝ) := exp (z * (x:ℂ) * I)
def speed (z : ℂ) (x : ℝ) := wave z x * ((x:ℂ) * I)

lemma wave_cont (z : ℂ) : Continuous (wave z) := by unfold wave;fun_prop

lemma speed_cont (z : ℂ) : Continuous (speed z) := by unfold speed wave;fun_prop

lemma wave_deriv (z : ℂ) (x : ℝ) :
    HasDerivAt (fun w : ℂ => wave w x) (speed z x) z := by
  simpa only [speed,wave,id_eq,one_mul] using
    (((hasDerivAt_id' z).mul_const (x:ℂ)).mul_const I).cexp

lemma wave_len (z : ℂ) (x : ℝ) :
    ‖wave z x‖ = Real.exp (-(z.im*x)) := by
  simp [wave,norm_exp]

lemma wave_le {z : ℂ} (h : z ∈ D) {x : ℝ} (hx : 0 ≤ x) :
    ‖wave z x‖ ≤ 1 := by
  rw [wave_len,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg h hx)

lemma speed_le {z : ℂ} {a x : ℝ} (ha : 0 < a) (h : a ≤ z.im) (hx : 0 ≤ x) :
    ‖speed z x‖ ≤ a⁻¹ := by
  rw [speed,norm_mul,wave_len,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,
    abs_of_nonneg hx,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),← div_eq_mul_inv,
    le_div_iff₀ ha]
  linarith only [mul_le_mul_of_nonneg_right h hx,Real.add_one_le_exp (z.im*x)]

variable (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, 0 ≤ x)

def laplace (z : ℂ) := ∫ x, wave z x ∂ν

omit [IsFiniteMeasure ν] in
lemma laplace_real (t : ℝ) : laplace ν t = charFun ν t := by
  rw [charFun_apply_real];rfl

include hν

lemma wave_int {z : ℂ} (hz : z ∈ D) : Integrable (wave z) ν :=
  (integrable_const (1:ℝ)).mono' (wave_cont _).aestronglyMeasurable
    (by filter_upwards [hν] with x hx using wave_le hz hx)

lemma laplace_cont : ContinuousOn (laplace ν) D := by
  intro z _
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall (fun w => (wave_cont w).aestronglyMeasurable)) _ (integrable_const _)
  · filter_upwards with x
    exact (by unfold wave;fun_prop : Continuous (fun w => wave w x)).continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with w hw
  filter_upwards [hν] with x hx using wave_le hw hx

lemma laplace_diff : DifferentiableOn ℂ (laplace ν) H := by
  intro z hz
  have ha := half_pos (show 0 < z.im from hz)
  have hs : {w : ℂ | z.im/2 < w.im} ∈ 𝓝 z :=
    isOpen_lt continuous_const continuous_im |>.mem_nhds (half_lt_self (show 0 < z.im from hz))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := wave) (F' := speed) hs
    (Eventually.of_forall fun w => (wave_cont w).aestronglyMeasurable)
    (wave_int ν hν (subsetD hz)) (speed_cont z).aestronglyMeasurable ?_
    (integrable_const (z.im/2)⁻¹)
    (Eventually.of_forall fun x w _ => wave_deriv w x)).2.differentiableAt.differentiableWithinAt
  filter_upwards [hν] with x hx
  intro w hw
  exact speed_le ha (le_of_lt (show z.im/2 < w.im from hw)) hx

theorem laplace_nice : Nice (laplace ν) := by
  refine ⟨laplace_diff ν hν,laplace_cont ν hν,ν.real univ,measureReal_nonneg,fun z hz => ?_⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  have he : ∫ _ : ℝ, (1:ℝ) ∂ν = ν.real univ := by simp
  rw [← he]
  exact integral_mono_ae (wave_int ν hν hz).norm (integrable_const _)
    (by filter_upwards [hν] with x hx using wave_le hz hx)

end Upper
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
def Positive (q : Spacetime) : Prop := ∀ p ∈ forwardCone, 0 ≤ inner ℝ p q

namespace Upper
open Complex
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

include hr

lemma diagonal (u : T.H.carrier) (q : Spacetime) (hq : Positive q) :
    ∃ F, Nice F ∧ ∀ t : ℝ, F t = inner ℂ u (T.theory.translations.operator (t • q) u) := by
  let μ := T.theory.energyMomentum.diagonal u
  let b := fun p : Spacetime => inner ℝ p q
  have hc : Continuous b := continuous_id.inner continuous_const
  have hv : ∀ᵐ x ∂(μ.map b), 0 ≤ x := by
    rw [ae_iff,show {a : ℝ | ¬ 0 ≤ a} = Iio 0 by ext;simp,
      Measure.map_apply hc.measurable measurableSet_Iio]
    apply measure_mono_null _ (YMProjected.diagonal_eq_zero_of_proj_eq_zero _ u
      YMProjected.measurableSet_forwardCone_compl hr.wightman.w0.positiveEnergy)
    exact fun p hp hin => not_lt_of_ge (hq p hin) hp
  refine ⟨laplace (μ.map b),laplace_nice _ hv,fun t => ?_⟩
  rw [laplace_real]
  exact (char_axis μ q t).trans (hr.wightman.w0.spectralRepresentation u _)

theorem polar (u v : T.H.carrier) (q : Spacetime) (hq : Positive q) :
    ∃ F, Nice F ∧ ∀ t : ℝ, F t = inner ℂ u (T.theory.translations.operator (t • q) v) := by
  obtain ⟨A,hA,ha⟩ := diagonal T hr (u+v) q hq
  obtain ⟨B,hB,hb⟩ := diagonal T hr (u-v) q hq
  obtain ⟨E,hE,he⟩ := diagonal T hr (u+I • v) q hq
  obtain ⟨F,hF,hf⟩ := diagonal T hr (u-I • v) q hq
  refine ⟨_,(((hA.sub hB).sub ((fixed I).mul hE)).add ((fixed I).mul hF)).mul
    (fixed (4:ℂ)⁻¹),fun t => ?_⟩
  simp only [ha,hb,he,hf,map_add,map_sub,inner_add_left,inner_add_right,map_smul,
    inner_smul_left,inner_smul_right,conj_I,← pow_two,I_sq,inner_sub_left,inner_sub_right,
    mul_add,← mul_assoc,mul_neg,neg_neg,one_mul,neg_one_mul,mul_sub,sub_sub]
  ring

end Upper
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Upper
open Complex

theorem limit {F : ℕ → ℂ → ℂ} (h : ∀ i, Nice (F i))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t : ℝ,
      ‖F m t - F n t‖ ≤ ε) :
    ∃ G, Nice G ∧ ∀ t : ℝ, Tendsto (fun n => F n t) atTop (𝓝 (G t)) := by
  have ha : UniformCauchySeqOn F atTop D := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := hc (ε/3) (by positivity)
    refine ⟨N,fun m hm n hn z hz => ?_⟩
    rw [dist_eq_norm]
    exact (maximum ((h m).sub (h n)) (by positivity) (hN m hm n hn) z hz).trans_lt
      (by linarith)
  let G := fun z => limUnder atTop (fun n => F n z)
  have hu : TendstoUniformlyOn F G atTop D :=
    ha.tendstoUniformlyOn_of_tendsto fun _ hz =>
      tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (ha.cauchySeq hz))
  refine ⟨G,⟨?_,?_,?_⟩,fun t => hu.tendsto_at (real_mem t)⟩
  · exact (hu.mono subsetD).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun i => (h i).diff) openH
  · exact hu.continuousOn (Eventually.of_forall fun i => (h i).cont).frequently
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos).exists
  obtain ⟨A,hA,hb⟩ := (h n).bound
  refine ⟨1+A,by positivity,fun z hz => ?_⟩
  exact (norm_le_norm_sub_add (G z) (F n z)).trans (add_le_add
    (by simpa only [dist_eq_norm] using (hn z hz).le) (hb z hz))

lemma damp_weight (t : ℝ) : (2+|t|)*‖damp 1 t‖ ≤ 3 := by
  have hp := pole_bound 1 t (real_mem t)
  have ht : |t| ≤ ‖pole 1 t‖ := by
    nlinarith [pole_sq 1 t,sq_abs t,abs_nonneg t]
  rw [damp,norm_div,ofReal_one,norm_one,← mul_div_assoc,mul_one,
    div_le_iff₀ (by linarith)]
  linarith

end Upper
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
def Poly {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ M : ℕ, ∀ t : ℝ, ‖f t‖ ≤ K * (2+|t|)^M

namespace Upper
open Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem weighted (V : ℝ → E) (hv : Poly V) {S : Set E} (hs : Dense S)
    (he : ∀ u ∈ S, ∃ F, Nice F ∧ ∀ t : ℝ, F t = inner ℂ u (V t)) (u : E)
    {r : ℝ} (hr : 0 < r) (hz : ∀ t : ℝ, |t| < r → inner ℂ u (V t) = 0)
    (t : ℝ) : inner ℂ u (V t) = 0 := by
  obtain ⟨K,hK,M,hM⟩ := hv
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (hs u)
  choose F hf h using fun n => he (v n) (hv n)
  let G := fun n z => F n z * damp 1 z ^ M
  have hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x : ℝ,
      ‖G m x - G n x‖ ≤ ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (ε / (K * 3^M)) (by positivity)
    refine ⟨N,fun m hm n hn x => ?_⟩
    have hh := hN m hm n hn
    rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at hh
    unfold G
    rw [← sub_mul,h m,h n,← inner_sub_left,norm_mul,norm_pow]
    calc
      _ ≤ ‖v m - v n‖ * (K * (2+|x|)^M) * ‖damp 1 x‖^M := by
        gcongr
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _))
      _ = ‖v m - v n‖ * (K * ((2+|x|)*‖damp 1 x‖)^M) := by rw [mul_pow];ring
      _ ≤ ‖v m - v n‖ * (K * 3^M) := by gcongr;exact damp_weight x
      _ ≤ ε := hh.le
  obtain ⟨P,hP,hp⟩ := limit (F := G)
    (fun n => (hf n).mul ((damp_nice one_pos).pow M)) hc
  have heq (x : ℝ) : P x = inner ℂ u (V x) * damp 1 x ^ M := by
    apply tendsto_nhds_unique (hp x)
    simp only [G,h]
    exact (ht.inner tendsto_const_nhds).mul tendsto_const_nhds
  have he' : P t = 0 := unique hP hr (by
    intro x hx
    rw [heq,hz x hx,zero_mul]) t
  rw [heq] at he'
  have hn : damp 1 t ≠ 0 := div_ne_zero (by simp) (pole_ne one_pos t (real_mem t))
  exact (mul_eq_zero.mp he').resolve_right (pow_ne_zero _ hn)

end Upper
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap

inductive Beam : Spacetime → Prop where
  | plus : Beam plusRay
  | minus : Beam minusRay
  | frame {v : Spacetime} (h : Beam v) (B : ProperLorentz) : Beam (B.val.val v)

lemma Beam.forward {v : Spacetime} (h : Beam v) : v ∈ forwardCone := by
  induction h with
  | frame _ B ih => exact (B.property.2.2 _).mpr ih
  | plus | minus =>
    change ‖spatial _‖ ≤ (1:ℝ)
    apply le_of_sq_le_sq _ (by norm_num)
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    norm_num [spatial,plusRay,minusRay];rfl

lemma inner_space (p q : Spacetime) :
    inner ℝ p q = inner ℝ (spatial p) (spatial q) + time p * time q := by
  rw [PiLp.inner_apply,Fin.sum_univ_four,PiLp.inner_apply,Fin.sum_univ_three]
  change _ = _ + p 3 * q 3
  simp only [Real.inner_apply];rfl

lemma Beam.pos {v : Spacetime} (h : Beam v) : Positive v := by
  intro p hp
  have hh : ‖spatial p‖ * ‖spatial v‖ ≤ time p * time v :=
    mul_le_mul hp h.forward (norm_nonneg _) ((norm_nonneg _).trans hp)
  have he := (abs_real_inner_le_norm (spatial p) (spatial v)).trans hh
  rw [inner_space]
  linarith [(abs_le.mp he).1]

lemma generators (i : Axis) : ∃ v w : Spacetime, Beam v ∧ Beam w ∧
    (v - w = (2:ℝ) • axis i ∨ v + w = (2:ℝ) • axis i) := by
  obtain ⟨B,hB,hB'⟩ := cycle_axes
  fin_cases i
  · exact ⟨_,_,.plus,.minus,Or.inl ray_diff⟩
  · exact ⟨_,_,.frame .plus B,.frame .minus B,
      Or.inl (by rw [← map_sub,ray_diff,map_smul,hB];rfl)⟩
  · exact ⟨_,_,.frame (.frame .plus B) B,.frame (.frame .minus B) B,
      Or.inl (by rw [← map_sub,← map_sub,ray_diff,map_smul,hB,map_smul,hB'];rfl)⟩
  · exact ⟨_,_,.plus,.minus,Or.inr ray_sum⟩

lemma spread (P : Spacetime → Prop) (h0 : P 0)
    (h : ∀ q, Beam q → ∀ x, P x → ∀ t : ℝ, P (x + t • q)) (x : Spacetime) : P x := by
  have move (y : Spacetime) (hy : P y) (i : Axis) : P (y + x i • axis i) := by
    obtain ⟨v,w,hv,hw,he⟩ := generators i
    have hh := h v hv y hy (x i/2)
    rcases he with he|he
    · have ha := h w hw _ hh (-(x i/2))
      rwa [add_assoc,neg_smul,← sub_eq_add_neg,← smul_sub,he,smul_smul,
        div_mul_cancel₀ _ (by norm_num)] at ha
    · have ha := h w hw _ hh (x i/2)
      rwa [add_assoc,← smul_add,he,smul_smul,div_mul_cancel₀ _ (by norm_num)] at ha
  have he : 0 + x 0 • axis 0 + x 1 • axis 1 + x 2 • axis 2 + x 3 • axis 3 = x := by
    ext i
    fin_cases i <;> norm_num [axis,EuclideanSpace.single,PiLp.single_apply,Fin.ext_iff] <;> rfl
  exact he ▸ move _ (move _ (move _ (move _ h0 0) 1) 2) 3
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

def carry (q : Spacetime) (x : domain T) : domain T :=
  ⟨T.theory.translations.operator q x.val,by
    rw [← T.theory.translationCompatibility]
    exact hr.wightman.w2.domainInvariant _ x.property⟩

@[simp] lemma carry_val (q : Spacetime) (x : domain T) :
    (carry T hr q x).val = T.theory.translations.operator q x.val := rfl

lemma carry_add (a b : Spacetime) (x : domain T) :
    carry T hr (a+b) x = carry T hr a (carry T hr b x) := by
  apply Subtype.ext
  simp only [carry_val,← T.theory.translations.add,ContinuousLinearMap.comp_apply]

lemma carry_zero (x : domain T) : carry T hr 0 x = x := by
  apply Subtype.ext
  rw [carry_val,T.theory.translations.identity]
  rfl

def moved (q : Spacetime) (w : Word T) : Word T :=
  w.map fun z => (move T q z.1,Schwartz.shift z.2 q)

lemma moved_eq (q : Spacetime) (w : Word T) :
    moved T q w = transform T (T.theory.poincare.pureTranslation q) w := by
  unfold moved transform
  have he (f : SFun) : Schwartz.shift f q =
      T.theory.poincare.onTests (T.theory.poincare.pureTranslation q) f := by
    ext x
    exact (translate_test T q f x).symm
  simp_rw [he]
  rfl

lemma carry_act (q : Spacetime) (w : Word T) (x : domain T) :
    carry T hr q (act T w x) = act T (moved T q w) (carry T hr q x) := by
  rw [moved_eq]
  let s := T.theory.poincare.pureTranslation q
  induction w with
  | nil => rfl
  | cons z w ih =>
    apply Subtype.ext
    rw [carry_val,← T.theory.translationCompatibility]
    change T.theory.poincare.onStates s (T.theory.fields.field z.1 z.2 (act T w x)).val =
      (T.theory.fields.field (T.theory.poincare.onLabels s z.1) (T.theory.poincare.onTests s z.2)
        (act T (transform T s w) (carry T hr q x))).val
    rw [hr.wightman.w2.fieldCovariance,← ih]
    congr 2
    exact Subtype.ext (by rw [carry_val,← T.theory.translationCompatibility])

lemma carry_word (q : Spacetime) (w : Word T) :
    carry T hr q (T.theory.fields.vector w) = T.theory.fields.vector (moved T q w) := by
  apply Subtype.ext
  rw [carry_val,← T.theory.translationCompatibility,moved_eq]
  exact transform_vec T hr _ _

include hr in
lemma moved_cancel (q : Spacetime) (w : Word T) : moved T q (moved T (-q) w) = w := by
  have he (f : SFun) : Schwartz.shift (Schwartz.shift f (-q)) q = f := by
    ext x
    rw [Schwartz.shift_apply,Schwartz.shift_apply,sub_neg_eq_add,sub_add_cancel]
  induction w with
  | nil => rfl
  | cons z w ih =>
    simp only [moved,List.map_cons] at ih ⊢
    rw [← move_add T hr,add_neg_cancel,move_zero T hr,he,ih]
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

def Probe (u : T.H.carrier) : Prop :=
  ∀ (v : Word T) (x : domain T) (q : Spacetime), Beam q →
    (∀ᶠ t : ℝ in 𝓝 0, inner ℂ u (act T v (carry T hr (t • q) x)).val = 0) →
    ∀ t : ℝ, inner ℂ u (act T v (carry T hr (t • q) x)).val = 0

def Growth : Prop :=
  ∀ (v : Word T) (x : domain T) (q : Spacetime), Beam q →
    Poly (fun t : ℝ => (act T v (carry T hr (t • q) x)).val)

lemma extend_test (v : Word T) (x : domain T) {q : Spacetime} (hq : Beam q)
    (u : T.H.carrier) (hu : u ∈ domain T) :
    ∃ F, Upper.Nice F ∧ ∀ t : ℝ, F t = inner ℂ u (act T v (carry T hr (t • q) x)).val := by
  let y : domain T := ⟨u,hu⟩
  obtain ⟨F,hF,h⟩ := Upper.polar T hr (act T (reflected T v) y).val x.val _ hq.pos
  exact ⟨F,hF,fun t => (h t).trans (move_left T hr v y (carry T hr (t • q) x)).symm⟩

lemma probe_domain (u : T.H.carrier) (hu : u ∈ domain T) : Probe T hr u := by
  intro v x q hq h0 t
  obtain ⟨F,hF,h⟩ := extend_test T hr v x hq u hu
  obtain ⟨r,hr,hz⟩ := Metric.eventually_nhds_iff.mp h0
  rw [← h]
  exact Upper.unique hF hr (fun a ha => (h a).trans (hz (by simpa using ha))) t

lemma probe_all (hg : Growth T hr) (u : T.H.carrier) : Probe T hr u := by
  intro v x q hq h0 t
  obtain ⟨r,hr',hz⟩ := Metric.eventually_nhds_iff.mp h0
  exact Upper.weighted _ (hg v x q hq) hr.wightman.w1.domain.denseDomain
    (extend_test T hr v x hq) u hr' (fun a ha => hz (by simpa using ha)) t

lemma propagate {u : T.H.carrier} (hu : Probe T hr u) (v : Word T) (x : domain T)
    (h : ∀ᶠ a : Spacetime in 𝓝 0, inner ℂ u (act T v (carry T hr a x)).val = 0)
    (a : Spacetime) : inner ℂ u (act T v (carry T hr a x)).val = 0 := by
  let P := fun y : Spacetime =>
    ∀ᶠ z : Spacetime in 𝓝 y, inner ℂ u (act T v (carry T hr z x)).val = 0
  have hs : P a := by
    refine spread P h ?_ a
    intro q hq y hy t
    have hc : Tendsto (fun z : Spacetime => z - t • q) (𝓝 (y+t • q)) (𝓝 y) := by
      simpa using (show Continuous (fun z : Spacetime => z - t • q) by fun_prop).tendsto (y+t • q)
    filter_upwards [hc.eventually (eventually_eventually_nhds.mpr hy)] with z hz
    have ht : Tendsto (fun s : ℝ => s • q + (z - t • q)) (𝓝 0) (𝓝 (z - t • q)) := by
      simpa using (show Continuous (fun s : ℝ => s • q + (z-t • q)) by fun_prop).tendsto 0
    have hh := ht.eventually hz
    simp only [carry_add] at hh
    have he := hu v _ q hq hh t
    rw [← carry_add,add_sub_cancel] at he
    exact he
  exact hs.self_of_nhds
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

def Localized (A : Set Spacetime) (w : Word T) : Prop :=
  ∀ z ∈ w, tsupport z.2 ⊆ A

def Silent (u : T.H.carrier) (v : Word T) (x : Spacetime) (r : ℝ) : Prop :=
  ∀ w : Word T, Localized T (closedBall x r) w → inner ℂ u (vec T (v ++ w)) = 0

lemma shift_ball (x a : Spacetime) (r : ℝ) (f : SFun)
    (h : tsupport f ⊆ closedBall x r) :
    tsupport (Schwartz.shift f a) ⊆ closedBall (x+a) r := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  have hh : dist (z-a) x ≤ r := h (subset_closure
    (show z - a ∈ support f from hz))
  rw [mem_closedBall,dist_eq_norm,add_comm x,← sub_sub]
  rwa [dist_eq_norm] at hh

lemma moved_ball (x a : Spacetime) (r : ℝ) (w : Word T)
    (h : Localized T (closedBall x r) w) :
    Localized T (closedBall (x+a) r) (moved T a w) := by
  intro z hz
  obtain ⟨z,hin,rfl⟩ := List.mem_map.mp hz
  exact shift_ball x a r z.2 (h z hin)

lemma move_ball (x a : Spacetime) (r : ℝ) (w : Word T)
    (h : Localized T (closedBall x (r/2)) w) (ha : ‖a‖ ≤ r/2) :
    Localized T (closedBall x r) (moved T a w) := by
  intro z hz y hy
  have hh := mem_closedBall.mp (moved_ball T x a _ w h z hz hy)
  have he : dist (x+a) x = ‖a‖ := by rw [dist_eq_norm,add_sub_cancel_left]
  exact mem_closedBall.mpr ((dist_triangle _ (x+a) _).trans (by linarith))

lemma relocate {u : T.H.carrier} (hu : Probe T hr u) {v : Word T} {x : Spacetime}
    {r : ℝ} (hpos : 0 < r) (h : Silent T u v x r) (y : Spacetime) :
    Silent T u v y (r/2) := by
  intro w hw
  let a := y-x
  let w' := moved T (-a) w
  have hh : Localized T (closedBall x (r/2)) w' := by
    have he : y + (-a) = x := by unfold a;abel
    exact he ▸ moved_ball T y (-a) _ w hw
  have hs : ∀ᶠ b : Spacetime in 𝓝 0,
      inner ℂ u (act T v (carry T hr b (T.theory.fields.vector w'))).val = 0 := by
    filter_upwards [closedBall_mem_nhds (0 : Spacetime) (half_pos hpos)] with b hb
    rw [carry_word,← vec_act]
    exact h _ (move_ball T x b r w' hh (by simpa using hb))
  have he := propagate T hr hu v _ hs a
  rwa [carry_word,← vec_act,moved_cancel T hr] at he
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

lemma arbitrary_tail {u : T.H.carrier} (hu : Probe T hr u) (w : Word T)
    {v : Word T} {x : Spacetime} {r : ℝ} (hpos : 0 < r) (h : Silent T u v x r) :
    inner ℂ u (vec T (v ++ w)) = 0 := by
  induction w generalizing v x r with
  | nil => exact h [] (by simp [Localized])
  | cons z w ih =>
    refine local_slot T hr v w z.1 u (half_pos hpos) ?_ z.2
    intro y f hf
    have hs : Silent T u (v ++ [(z.1,f)]) y (r/2) := by
      intro b hb
      rw [List.append_assoc,List.singleton_append]
      apply relocate T hr hu hpos h y
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hf
      exact hb a ha
    simpa only [List.append_assoc,List.singleton_append] using ih (half_pos hpos) hs

theorem total {u : T.H.carrier} (hu : Probe T hr u) {x : Spacetime} {r : ℝ}
    (hpos : 0 < r) (h : ∀ w : Word T, Localized T (closedBall x r) w →
      inner ℂ u (vec T w) = 0) : u = 0 := by
  have hd : domain T ≤ LinearMap.ker (innerSL ℂ u).toLinearMap := by
    rw [domain,hr.wightman.w1.domain.cyclicVacuum,Submodule.span_le]
    rintro _ ⟨w,rfl⟩
    exact arbitrary_tail T hr hu w (v := []) (x := x) hpos h
  have hc := isClosed_eq (innerSL ℂ u).continuous (continuous_const (y := (0 : ℂ)))
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  exact closure_minimal (s := (domain T : Set T.H.carrier)) (fun _ hx => hd hx)
    hc (hr.wightman.w1.domain.denseDomain u)

include hr in
theorem weak_RS (u : domain T) {x : Spacetime} {r : ℝ}
    (hpos : 0 < r) (h : ∀ w : Word T, Localized T (closedBall x r) w →
      inner ℂ u.val (vec T w) = 0) : u.val = 0 :=
  total T hr (probe_domain T hr _ u.property) hpos h
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap

lemma separate_balls (x : Spacetime) (u v : Spacetime)
    (hu : u ∈ closedBall x 1) (hv : v ∈ closedBall (x+(5:ℝ) • axis 0) 1) :
    u - v ∈ spacelike := by
  let w := u-v
  let a := (5:ℝ) • axis 0
  have hh : ‖w+a‖ ≤ 2 := by
    have h : w+a = (u-x)-(v-(x+a)) := by unfold w;abel
    rw [h]
    exact (norm_sub_le _ _).trans (by
      rw [← dist_eq_norm,← dist_eq_norm]
      linarith [mem_closedBall.mp hu,show dist v (x+a) ≤ 1 from hv])
  have ht := (PiLp.norm_apply_le (w+a) 3).trans hh
  have hs := (PiLp.norm_apply_le (w+a) 0).trans hh
  have ha : a 3 = 0 := by norm_num [a,axis,EuclideanSpace.single,PiLp.single_apply,Fin.ext_iff]
  have hb : a 0 = 5 := by norm_num [a,axis,EuclideanSpace.single,PiLp.single_apply,Fin.ext_iff]
  change ‖w 3 + a 3‖ ≤ 2 at ht
  change ‖w 0 + a 0‖ ≤ 2 at hs
  rw [ha,add_zero,Real.norm_eq_abs,abs_le] at ht
  rw [hb,Real.norm_eq_abs,abs_le] at hs
  change minkowskiSquare w < 0
  rw [msq]
  nlinarith [sq_nonneg (w 1),sq_nonneg (w 2)]

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

include hr

lemma commute_words {v w : Word T} {A B : Set Spacetime}
    (h : ∀ u ∈ A, ∀ z ∈ B, u-z ∈ spacelike)
    (hv : Localized T A v) (hw : Localized T B w) : Commute (act T v) (act T w) := by
  have hc (z : Obs T × SFun) (hz : z ∈ v) :
      Commute (T.theory.fields.field z.1 z.2) (act T w) := by
    induction w with
    | nil => exact Commute.one_right _
    | cons b w ih =>
      have hf : Commute (T.theory.fields.field z.1 z.2) (T.theory.fields.field b.1 b.2) :=
        LinearMap.ext (hr.wightman.w3.locality _ _ _ _
          (fun a ha c hc => h a (hv z hz ha) c (hw b List.mem_cons_self hc)))
      exact hf.mul_right (ih (fun d hd => hw d (List.mem_cons_of_mem _ hd)))
  clear hv
  induction v with
  | nil => exact Commute.one_left _
  | cons z v ih =>
    exact (hc z List.mem_cons_self).mul_left (ih (fun d hd => hc d (List.mem_cons_of_mem _ hd)))

theorem separating {v : Word T} {x : Spacetime} (hv : Localized T (closedBall x 1) v)
    (hz : vec T v = 0) : act T v = 0 := by
  have h (u : domain T) : (act T (reflected T v) u).val = 0 := by
    refine weak_RS T hr _ (x := x+(5:ℝ) • axis 0) one_pos ?_
    intro w hw
    rw [vec,← move_left T hr,← act_vac]
    have hc := commute_words T hr (fun a ha b hb => separate_balls x a b ha hb) hv hw
    have he := LinearMap.congr_fun hc.eq T.theory.fields.vacuum
    simp only [Module.End.mul_apply,act_vac] at he
    have hz' : T.theory.fields.vector v = 0 := Subtype.ext hz
    rw [act_vac,he,hz',map_zero,Submodule.coe_zero,inner_zero_right]
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  change inner ℂ (act T v u).val (act T v u).val = 0
  rw [move_left T hr,h,inner_zero_left]
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

def observe : Obs T →ₗ[ℂ] ((SFun × T.H.carrier) → ℂ) where
  toFun l p := inner ℂ p.2 (T.theory.fields.field l p.1 T.theory.fields.vacuum).val
  map_add' l m := by funext p;simp
  map_smul' c l := by funext p;simp

lemma observe_at (l : Obs T) (f : SFun) (u : T.H.carrier) :
    observe T l (f,u) = inner ℂ u (T.theory.fields.field l f T.theory.fields.vacuum).val := rfl

include hr

theorem observe_inj : Injective (observe T) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro l hl
  by_contra hn
  obtain ⟨f,hf⟩ := hr.faithful l hn
  apply hf
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  refine Schwartz.local_to_global (P := fun a => (T.theory.fields.field l a z).val = 0)
    one_pos (by simp) (fun a b ha hb => ?_)
    (isClosed_eq (hr.wightman.w1.domain.tempered l z) continuous_const) ?_ f
  · rw [map_add,LinearMap.add_apply,Submodule.coe_add,ha,hb,add_zero]
  intro x a ha
  have hv : Localized T (closedBall x 1) [(l,a)] := by
    intro b hb
    rw [List.mem_singleton.mp hb]
    exact ha
  have hz : vec T [(l,a)] = 0 :=
    (inner_self_eq_zero (𝕜 := ℂ)).mp (congrFun hl (a,vec T [(l,a)]))
  exact congrArg Subtype.val (LinearMap.congr_fun (separating T hr hv hz) z)

lemma observe_shift (l : Obs T) (a : Spacetime) (f : SFun) (u : T.H.carrier) :
    observe T (move T a l) (f,u) =
    observe T l (Schwartz.shift f (-a),T.theory.translations.operator (-a) u) := by
  have he := frame_inner T (T.theory.poincare.pureTranslation (-a)) u
    (vec T [(move T a l,f)])
  rw [T.theory.translationCompatibility,vec,← carry_val T hr,carry_word] at he
  simp only [moved,List.map_cons,List.map_nil,← move_add T hr,neg_add_cancel,move_zero T hr] at he
  exact he.symm

theorem observe_cont (l : Obs T) :
    Continuous (fun a => observe T (move T a l)) := by
  refine continuous_pi fun ⟨f,u⟩ => ?_
  simp_rw [observe_shift T hr,observe_at]
  exact ((T.theory.translations.stronglyContinuous u).comp continuous_neg).inner
    ((hr.wightman.w1.domain.tempered l _).comp ((Schwartz.shift_cont f).comp continuous_neg))

theorem observe_path (v : Spacetime) (l : Obs T) :
    Continuous (fun t => observe T (path T v t l)) :=
  (observe_cont T hr l).comp (continuous_id.smul continuous_const)
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

include hr

theorem finite_orbit (v : Spacetime) (l : Obs T) :
    FiniteDimensional ℂ (orbit T v l) := by
  let f := fun t => path T v t l
  have hf : Continuous (observe T ∘ f) := observe_path T hr v l
  obtain ⟨d,U,ho,hn,hu⟩ := grade_patch T hr _ (observe_inj T hr) f hf
  let V := Submodule.span ℂ (f '' U)
  have hle : V ≤ LinearMap.range (T.toLabel d) :=
    Submodule.span_le.mpr (by rintro _ ⟨t,ht,rfl⟩; exact hu t ht)
  let _ : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le hle
  have hfg : V.FG := Module.Finite.iff_fg.mp inferInstance
  obtain ⟨s,hs,hsV⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (f '' U)).mp hfg
  have hnear : ∀ᶠ r : ℝ in 𝓝 0, ∀ x ∈ s, path T v r x ∈ V := by
    refine (s.eventually_all).mpr fun x hx => ?_
    obtain ⟨t,ht,rfl⟩ := hs hx
    have H : Tendsto (fun r : ℝ => r+t) (𝓝 0) (𝓝 t) := by
      simpa using (show Continuous (fun r : ℝ => r+t) by fun_prop).tendsto 0
    filter_upwards [H.eventually (ho.mem_nhds ht)] with r hr'
    exact Submodule.subset_span (s := f '' U) ⟨r+t,hr',path_add T hr v r t l⟩
  have hstable (r : ℝ) : ∀ x ∈ V, path T v r x ∈ V := by
    have ht : Tendsto (fun n : ℕ => r/(n+1:ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
    obtain ⟨n,hn⟩ := (ht.eventually hnear).exists
    let δ := r/((n:ℝ)+1)
    have hstep : V ≤ V.comap (path T v δ) := by
      change Submodule.span ℂ (f '' U) ≤ _
      rw [hsV]
      exact Submodule.span_le.mpr fun x hx => hn x hx
    intro x hx
    have hiter (m : ℕ) : path T v ((m:ℝ)*δ) x ∈ V := by
      induction m with
      | zero => simpa [path_zero T hr] using hx
      | succ m ih =>
        rw [Nat.cast_succ, add_mul,one_mul, add_comm, path_add T hr]
        exact hstep ih
    have hδ : ((n+1:ℕ):ℝ)*δ = r := by
      unfold δ; rw [Nat.cast_succ,mul_div_cancel₀ _ (by positivity)]
    simpa only [hδ] using hiter (n+1)
  apply Submodule.finiteDimensional_of_le (S₂ := V)
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  obtain ⟨u,hu'⟩ := hn
  have h1 := hstable (t-u) (f u) (Submodule.subset_span (mem_image_of_mem f hu'))
  rw [show f u = path T v u l from rfl, ← path_add T hr, sub_add_cancel] at h1
  exact h1

lemma no_character (v : Spacetime) (hv : Scalable v)
    (l : Obs T) (hl : l ≠ 0) (χ : ℝ → ℂ)
    (he : ∀ t, path T v t l = χ t • l) (t : ℝ) : χ t = 1 := by
  have hn : observe T l ≠ 0 := (map_ne_zero_iff _ (observe_inj T hr)).mpr hl
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  change observe T l x ≠ 0 at hx
  have hχ : Continuous χ := by
    have hf : χ = fun r => observe T (path T v r l) x / observe T l x := by
      funext r
      rw [he r,map_smul,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hx]
    rw [hf]
    exact ((continuous_apply x).comp (observe_path T hr v l)).div_const _
  have hχ0 : χ 0 = 1 := by
    have h := he 0
    rw [path_zero T hr] at h
    exact (smul_left_injective ℂ hl) (h.symm.trans (one_smul ℂ l).symm)
  have hc : χ '' Ici 0 ⊆ insert 1 {z | (move T v).HasEigenvalue z} := by
    rintro _ ⟨s,hs,rfl⟩
    rcases (show 0 ≤ s from hs).eq_or_lt with rfl|hs'
    · exact mem_insert_iff.mpr (Or.inl hχ0)
    obtain ⟨b,hb⟩ := hv s hs'
    let R := T.theory.poincare.onLabels (lorentz T b)
    have hne : R.symm l ≠ 0 := (map_ne_zero_iff _ R.symm.injective).mpr hl
    right
    apply Module.End.hasEigenvalue_iff.mpr
    intro hz
    have hm : R.symm l ∈ (move T v).eigenspace (χ s) := by
      rw [Module.End.mem_eigenspace_iff]
      apply R.injective
      have h := move_lorentz T hr b v (R.symm l)
      rw [hb] at h
      change R (move T v (R.symm l)) = path T v s (R (R.symm l)) at h
      rw [h, R.apply_symm_apply, he, map_smul, R.apply_symm_apply]
    rw [hz] at hm
    exact hne hm
  have hconst := ((countable_spec T hr (move T v)).insert 1).isTotallyDisconnected
    _ hc (isPreconnected_Ici.image χ hχ.continuousOn)
  have hp (r : ℝ) (hr' : 0 ≤ r) : χ r = 1 :=
    (hconst (mem_image_of_mem χ (show r ∈ Ici 0 from hr'))
      (mem_image_of_mem χ (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl))).trans hχ0
  rcases le_total 0 t with hp' | hn'
  · exact hp t hp'
  · have h := path_add T hr v t (-t) l
    rw [add_neg_cancel,path_zero T hr,he (-t),hp (-t) (neg_nonneg.mpr hn'),one_smul,he] at h
    exact (smul_left_injective ℂ hl) (h.symm.trans (one_smul ℂ l).symm)

lemma path_unipotent (v : Spacetime) (hv : Scalable v) (l : Obs T) :
    ∃ k : ℕ, ∀ t : ℝ, ((path T v t - 1)^k) l = 0 := by
  let V := orbit T v l
  let _ : FiniteDimensional ℂ V := finite_orbit T hr v l
  let A : ℝ → Module.End ℂ V := fun t => (path T v t).restrict (orbit_map T hr v l t)
  have hc (r s : ℝ) : A r ∘ₗ A s = A s ∘ₗ A r := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    change path T v r (path T v s x.val) = path T v s (path T v r x.val)
    rw [← path_add T hr, ← path_add T hr,add_comm]
  refine ⟨Module.finrank ℂ V,fun t => ?_⟩
  have hall (z : ℂ) (hz : (A t).HasEigenvalue z) : z = 1 := by
    let W := (A t).eigenspace z
    have hne : W ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hz
    let _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hne
    have hi (s : ℝ) (x : V) (hx : x ∈ W) : A s x ∈ W := by
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      have hh := LinearMap.congr_fun (hc t s) x
      simp only [LinearMap.comp_apply] at hh
      rw [hh,hx,map_smul]
    obtain ⟨x,hx,hx',χ,hχ⟩ := exists_common_eigenvector A hc
      (Module.finrank ℂ W) W Module.finrank_pos le_rfl hi
    have hx0 : (x.val : Obs T) ≠ 0 := fun he => hx' (Subtype.ext he)
    have h1 := no_character T hr v hv x.val hx0 χ
      (fun r => congrArg Subtype.val (hχ r)) t
    have h2 := (Module.End.mem_eigenspace_iff.mp hx).symm.trans (hχ t)
    exact (smul_left_injective ℂ hx' h2).trans h1
  let w : V := ⟨l, orbit_mem T hr v l⟩
  have hb (k : ℕ) : (((A t-1)^k) w).val = ((path T v t-1)^k) l := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply]
      change (path T v t-1) (((A t-1)^k) w).val = _
      rw [ih]
  rw [← hb,sole_eigenvalue (A t) hall w]
  rfl

lemma beam_unipotent {v : Spacetime} (h : Beam v) (l : Obs T) :
    ∃ k : ℕ, ∀ t : ℝ, ((path T v t - 1)^k) l = 0 := by
  induction h generalizing l with
  | plus => exact path_unipotent T hr _ scale_plus l
  | minus => exact path_unipotent T hr _ scale_minus l
  | @frame v h B ih =>
    obtain ⟨w,rfl⟩ := (T.theory.poincare.onLabels (lorentz T B)).surjective l
    obtain ⟨k,hk⟩ := ih w
    refine ⟨k,fun t => ?_⟩
    have he := move_conjugate T hr B (t • v) w k
    rw [map_smul] at he
    rw [path,← he,show ((move T (t • v)-1)^k) w = 0 from hk t,map_zero]
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Strip
open Complex

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [T2Space X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {U : Set ℂ} {F : ℂ → X → ℂ}

omit [T2Space X] [IsFiniteMeasureOnCompacts μ] in
lemma param_deriv (ho : IsOpen U) (hc : ∀ z ∈ U, Continuous (F z))
    (hf : ∀ x, DifferentiableOn ℂ (fun z => F z x) U)
    (z : ℂ) (hz : z ∈ U) :
    AEStronglyMeasurable (fun x => deriv (fun w => F w x) z) μ := by
  let L (w : ℂ) := if z+w ∈ U then fun x => w⁻¹ • (F (z+w) x - F z x) else fun _ => 0
  have hm (w : ℂ) : Continuous (L w) := by
    unfold L
    split_ifs with h
    · exact (continuous_const (y := w⁻¹)).smul ((hc _ h).sub (hc _ hz))
    exact continuous_const
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℂ)) (f := L)
    (fun w => (hm w).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  have ha : Tendsto (fun w => z+w) (𝓝[≠] (0:ℂ)) (𝓝 z) := by
    simpa only [add_zero] using
      (show Continuous (fun w : ℂ => z+w) by fun_prop).continuousWithinAt
        (x := 0) (s := ({0}ᶜ : Set ℂ)) |>.tendsto
  refine ((hf x).differentiableAt (ho.mem_nhds hz)).hasDerivAt.tendsto_slope_zero.congr' ?_
  filter_upwards [ha.eventually (ho.mem_nhds hz)] with w hw
  simp only [L,if_pos (show z+w ∈ U from hw)]

theorem integral_diff (ho : IsOpen U) {K : Set X} (hk : IsCompact K)
    (hj : ContinuousOn (uncurry F) (U ×ˢ univ))
    (hf : ∀ x, DifferentiableOn ℂ (fun z => F z x) U) :
    DifferentiableOn ℂ (fun z => ∫ x in K, F z x ∂μ) U := by
  have hs (z : ℂ) (hz : z ∈ U) : Continuous (F z) :=
    hj.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hz,mem_univ _⟩)
  intro z hz
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  obtain ⟨M,hM⟩ := ((isCompact_closedBall z r).prod hk).exists_bound_of_continuousOn
    (hj.mono (prod_mono hb (subset_univ _)))
  have hh {w : ℂ} (hw : w ∈ ball z (r/2)) : closedBall w (r/2) ⊆ closedBall z r := by
    intro v hv
    exact mem_closedBall.mpr ((dist_triangle v w z).trans (by
      linarith [mem_ball.mp hw,mem_closedBall.mp hv]))
  have hi {w : ℂ} (hw : w ∈ ball z (r/2)) : w ∈ U :=
    hb (hh hw (mem_closedBall_self (half_pos hr).le))
  have hi' : IntegrableOn (fun _ : X => M/(r/2)) K μ :=
    ContinuousOn.integrableOn_compact hk continuousOn_const
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F)
    (F' := fun w x => deriv (fun u => F u x) w) (ball_mem_nhds z (half_pos hr))
    (by filter_upwards [ho.mem_nhds hz] with w hw using (hs w hw).aestronglyMeasurable)
    (ContinuousOn.integrableOn_compact hk (hs z hz).continuousOn)
    (param_deriv ho hs hf z hz) ?_ hi' (Eventually.of_forall fun x w hw =>
      ((hf x).differentiableAt (ho.mem_nhds (hi hw))).hasDerivAt)).2.differentiableAt.differentiableWithinAt
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  intro w hw
  exact norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
    ((hf x).mono (closure_ball_subset_closedBall.trans ((hh hw).trans hb))).diffContOnCl
    (fun v hv => hM (v,x) ⟨hh hw (sphere_subset_closedBall hv),hx⟩)

end Strip
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Strip
open Complex
open Upper

def band (b : ℝ) : Set ℂ := {z | 0 < z.im ∧ z.im < b}

lemma band_open (b : ℝ) : IsOpen (band b) :=
  (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)

lemma band_conn (b : ℝ) : IsPreconnected (band b) :=
  ((convex_halfSpace_gt imCLM.toLinearMap.isLinear 0).inter
    (convex_halfSpace_lt imCLM.toLinearMap.isLinear b)).isPreconnected

lemma capped (r : ℝ) : closure (H ∩ ball (0:ℂ) r) ⊆ D ∩ closedBall 0 r :=
  subset_inter ((closure_mono inter_subset_left).trans clD)
    ((closure_mono inter_subset_right).trans closure_ball_subset_closedBall)

lemma probe_far {r : ℝ} (hr : 0 < r) (z : ℂ) (hz : z ∈ D) (ha : ‖z‖ = 4*r) :
    ‖probe r z‖ ≤ 1 := by
  have hp := norm_pole hr z
  have he : ‖damp r z‖ ≤ 1/2 := by
    rw [damp,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hr,
      div_le_iff₀ (hr.trans_le (pole_bound r z hz))]
    linarith
  rw [probe,norm_mul,norm_ofNat,norm_pow]
  nlinarith [norm_nonneg (damp r z)]

lemma cap_unique {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DiffContOnCl ℂ G (H ∩ ball (0:ℂ) (4*r))) (hz : ∀ w : ℂ, w.im = 0 → G w = 0)
    (z : ℂ) (h : z ∈ H ∩ ball (0:ℂ) (4*r)) (hp : 1 < ‖probe r z‖) : G z = 0 := by
  let U := H ∩ ball (0:ℂ) (4*r)
  have hu : Bornology.IsBounded U := isBounded_ball.subset inter_subset_right
  obtain ⟨M,hM⟩ := hu.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  have ht (n : ℕ) : ‖G z‖*‖probe r z‖^n ≤ M := by
    let P := fun w => G w * probe r w ^ n
    have hh := (probe_nice hr).pow n
    have hc : closure U ⊆ D := (capped _).trans inter_subset_left
    have hd : DiffContOnCl ℂ P U :=
      ⟨hg.differentiableOn.mul (hh.diff.mono inter_subset_left),hg.continuousOn.mul (hh.cont.mono hc)⟩
    rw [← norm_pow,← norm_mul]
    refine norm_le_of_forall_mem_frontier_norm_le hu hd ?_ (subset_closure h)
    intro w hw
    have hm := hM w (frontier_subset_closure hw)
    unfold P
    rcases frontier_inter_subset H (ball (0:ℂ) (4*r)) hw with h₁|h₂
    · have h0 : 0 = w.im := frontier_lt_subset_eq continuous_const continuous_im h₁.1
      rw [hz w h0.symm,zero_mul,norm_zero]
      exact (norm_nonneg _).trans hm
    have ha : ‖w‖ = 4*r := by simpa [mem_sphere] using frontier_ball_subset_sphere h₂.2
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (probe_far hr w (hc (frontier_subset_closure hw)) ha))).trans hm
  by_contra hn
  obtain ⟨n,hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt hp).eventually
    (eventually_gt_atTop (M/‖G z‖)) |>.exists
  exact (ht n).not_gt ((div_lt_iff₀' (norm_pos_iff.mpr hn)).mp hk)

end Strip
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Strip
open Complex
open Upper

def UniformZero (F : ℂ → ℂ) (c s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ y : ℝ in 𝓝[>] 0,
    ∀ x : ℝ, |x| < s → ‖F ((c:ℂ)+((x:ℂ)+(y:ℂ)*I))‖ < ε

def patch (F : ℂ → ℂ) (c : ℝ) (z : ℂ) :=
  if 0 < z.im then F ((c:ℂ)+z) else 0

lemma shift_mem {b : ℝ} (c : ℝ) (z : ℂ) : (c:ℂ)+z ∈ band b ↔ z ∈ band b := by
  simp [band]

lemma patch_cont {F : ℂ → ℂ} {c s : ℝ} (h : UniformZero F c s)
    (z : ℂ) (hz : z.im = 0) (hx : |z.re| < s) : ContinuousAt (patch F c) z := by
  rw [ContinuousAt,patch,if_neg (by linarith : ¬ 0 < z.im),Metric.tendsto_nhds]
  intro ε hε
  have hh : ∀ᶠ y : ℝ in 𝓝 0, y ∈ Ioi 0 →
      ∀ x : ℝ, |x| < s → ‖F ((c:ℂ)+((x:ℂ)+(y:ℂ)*I))‖ < ε :=
    eventually_nhdsWithin_iff.mp (h ε hε)
  have ht := continuous_im.tendsto z
  rw [hz] at ht
  filter_upwards [ht.eventually hh,continuous_re.abs.continuousAt.eventually (gt_mem_nhds hx)]
    with w hw hw'
  rw [dist_zero_right,patch]
  split_ifs with ha
  · have he := hw ha w.re hw'
    rwa [re_add_im] at he
  simpa using hε

theorem uniform_unique {F : ℂ → ℂ} {b c s : ℝ} (hb : 0 < b) (hs : 0 < s)
    (hf : DifferentiableOn ℂ F (band b)) (h : UniformZero F c s) :
    EqOn F 0 (band b) := by
  let r := min b s / 8
  have hr : 0 < r := by unfold r;positivity
  have hrb : 4*r < b := by unfold r;linarith [min_le_left b s]
  have hrs : 4*r < s := by unfold r;linarith [min_le_right b s]
  let U := H ∩ ball (0:ℂ) (4*r)
  let G := patch F c
  let B := fun z : ℂ => F ((c:ℂ)+z)
  have hd : DifferentiableOn ℂ B (band b) :=
    hf.comp ((differentiable_const _).add differentiable_id).differentiableOn
      (fun z hz => (shift_mem _ _).mpr hz)
  have hh (z : ℂ) (hz : z ∈ H) (hu : z ∈ closedBall (0:ℂ) (4*r)) :
      DifferentiableAt ℂ G z := by
    have hu' : ‖z‖ ≤ 4*r := by simpa using hu
    have he : z ∈ band b := ⟨hz,lt_of_le_of_lt (im_le_norm z) (hu'.trans_lt hrb)⟩
    refine (hd.differentiableAt ((band_open _).mem_nhds he)).congr_of_eventuallyEq ?_
    filter_upwards [openH.mem_nhds hz] with w hw
    exact if_pos (show 0 < w.im from hw)
  have hG : DiffContOnCl ℂ G U := by
    refine ⟨fun z hz => (hh z hz.1 (ball_subset_closedBall hz.2)).differentiableWithinAt,?_⟩
    intro z hz
    obtain ⟨hz',hu⟩ := capped _ hz
    rcases (show 0 ≤ z.im from hz').eq_or_lt with he|he
    · exact (patch_cont h z he.symm ((abs_re_le_norm z).trans_lt
        ((show ‖z‖ ≤ 4*r by simpa using hu).trans_lt hrs))).continuousWithinAt
    exact (hh z he hu).continuousAt.continuousWithinAt
  have heq : EqOn B 0 (band b) := by
    have hn := (probe_near hr).and (ball_mem_nhds 0 (show 0 < 4*r by positivity))
    obtain ⟨V,hV,ho,h0⟩ := _root_.mem_nhds_iff.mp hn
    have he : Tendsto (fun u : ℝ => (0:ℂ)+(u:ℂ)*I) (𝓝[>] 0) (𝓝[H] 0) := by
      simpa only [ofReal_zero] using approach 0
    obtain ⟨u,hu,hu'⟩ := ((he.eventually self_mem_nhdsWithin).and
      ((he.mono_right nhdsWithin_le_nhds).eventually (ho.mem_nhds h0))).exists
    let a : ℂ := 0 + (u:ℂ)*I
    have ha : a ∈ band b := ⟨hu,(im_le_norm a).trans_lt
      ((show ‖a‖ < 4*r by simpa [a] using (hV hu').2).trans hrb)⟩
    refine (hd.analyticOnNhd (band_open b)).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (band_conn b) ha ?_
    filter_upwards [openH.mem_nhds hu,ho.mem_nhds hu'] with z hz hz'
    have h1 := cap_unique hr hG (fun w hw => if_neg (by linarith : ¬ 0 < w.im))
      z ⟨hz,(hV hz').2⟩ (hV hz').1
    exact (show G z = B z from if_pos (show 0 < z.im from hz)).symm.trans h1
  intro z hz
  have ha : -(c:ℂ)+z ∈ band b := by simpa only [ofReal_neg] using (shift_mem (-c) _).mpr hz
  simpa [B] using heq ha

end Strip
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Strip
open Complex

def Vertical (F : ℂ → ℂ) : Prop :=
  ∀ x : ℝ, Tendsto (fun y : ℝ => F ((x:ℂ)+(y:ℂ)*I)) (𝓝[>] 0) (𝓝 0)

def horizontal (F : ℂ → ℂ) (y : ℝ) (x : ℝ) := F ((x:ℂ)+(y:ℂ)*I)

lemma along {F : ℂ → ℂ} {b y : ℝ} (hf : DifferentiableOn ℂ F (band b))
    (hy : y ∈ Ioo 0 b) : Continuous (horizontal F y) := by
  refine hf.continuousOn.comp_continuous
    (show Continuous (fun x : ℝ => (x:ℂ)+(y:ℂ)*I) by fun_prop) ?_
  intro x
  simpa [band] using (show 0 < y ∧ y < b from hy)

lemma near_zero {F : ℂ → ℂ} {b : ℝ} (hb : 0 < b) (hf : DifferentiableOn ℂ F (band b))
    (h : Vertical F) : ∃ c r : ℝ, 0 < r ∧ ∀ᶠ y : ℝ in 𝓝[>] 0,
    ∀ x ∈ Icc (c-2*r) (c+2*r), ‖horizontal F y x‖ ≤ 1 := by
  let d := fun n : ℕ => min b (1/((n:ℝ)+1))
  let S := fun n : ℕ => {x | ∀ y ∈ Ioo 0 (d n), ‖horizontal F y x‖ ≤ 1}
  have hs (n : ℕ) : IsClosed (S n) := by
    have he : S n = ⋂ y ∈ Ioo 0 (d n), {x | ‖horizontal F y x‖ ≤ 1} := by ext;simp [S]
    rw [he]
    exact isClosed_biInter (fun y hy =>
      isClosed_le (along hf ⟨hy.1,hy.2.trans_le (min_le_left _ _)⟩).norm continuous_const)
  have he : ⋃ n : ℕ, S n = univ := by
    refine eq_univ_of_forall (fun x => ?_)
    have hl := (h x).norm
    rw [norm_zero] at hl
    obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hl.eventually (gt_mem_nhds one_pos))
    obtain ⟨n,hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds ha)).exists
    exact mem_iUnion.mpr ⟨n,fun y hy =>
      (show ‖horizontal F y x‖ < 1 from ha'
        (show y ∈ Ioo 0 a from ⟨hy.1,hy.2.trans_le ((min_le_right _ _).trans (le_of_lt hn))⟩)).le⟩
  obtain ⟨n,c,hc⟩ := nonempty_interior_of_iUnion_of_closed hs he
  obtain ⟨R,hR,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hc)
  refine ⟨c,R/2,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < d n by unfold d;positivity)] with y hy
  intro x hx
  have hm : x ∈ closedBall c R := by
    rw [mem_closedBall,Real.dist_eq,abs_le]
    constructor <;> linarith [hx.1,hx.2]
  exact hh hm y hy

end Strip
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Strip
open Complex

variable {F : ℂ → ℂ} {b : ℝ}

lemma patch_L1 (hb : 0 < b) (hf : DifferentiableOn ℂ F (band b))
    (h : Vertical F) : ∃ c r : ℝ, 0 < r ∧
    Tendsto (fun y => ∫ x in Icc (c-2*r) (c+2*r), ‖horizontal F y x‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c,r,hr,hd⟩ := near_zero hb hf h
  let V := Icc (c-2*r) (c+2*r)
  refine ⟨c,r,hr,?_⟩
  have he : (0:ℝ) = ∫ _ in V, (0:ℝ) := by simp
  conv_rhs => rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
    (ContinuousOn.integrableOn_compact isCompact_Icc continuousOn_const)
    (Eventually.of_forall fun x => ?_)
  · filter_upwards [Ioo_mem_nhdsGT hb] with y hy using (along hf hy).norm.aestronglyMeasurable
  · filter_upwards [hd] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simpa only [norm_norm] using hy x hx
  simpa only [norm_zero,horizontal] using (h x).norm

def avg (F : ℂ → ℂ) (a : ℝ) (z : ℂ) := ∫ t : ℝ in (0:ℝ)..a, F (z+(t:ℂ))

lemma avg_diff (hf : DifferentiableOn ℂ F (band b)) {a : ℝ} (ha : 0 ≤ a) :
    DifferentiableOn ℂ (avg F a) (band b) := by
  unfold avg
  simp only [intervalIntegral.integral_of_le ha,← integral_Icc_eq_integral_Ioc]
  refine integral_diff (F := fun z (t : ℝ) => F (z+(t:ℂ))) (band_open _) isCompact_Icc ?_ ?_
  · refine hf.continuousOn.comp
      (show Continuous (fun p : ℂ × ℝ => p.1 + (p.2:ℂ)) by fun_prop).continuousOn ?_
    rintro ⟨z,t⟩ hz
    exact (by simpa [band] using (show z ∈ band b from hz.1))
  intro t
  refine hf.comp (show Differentiable ℂ (fun z : ℂ => z+(t:ℂ)) by fun_prop).differentiableOn ?_
  exact fun z hz => by simpa [band] using hz

lemma avg_value (F : ℂ → ℂ) (a c x y : ℝ) :
    avg F a ((c:ℂ)+((x:ℂ)+(y:ℂ)*I)) =
    ∫ t in (c+x)..(c+x+a), horizontal F y t := by
  unfold avg
  have he : (fun t : ℝ => F ((c:ℂ)+((x:ℂ)+(y:ℂ)*I)+(t:ℂ))) =
      fun t => horizontal F y (c+x+t) := by
    funext t
    unfold horizontal
    simp only [ofReal_add]
    congr 1
    ring
  rw [he,intervalIntegral.integral_comp_add_left,add_zero]

theorem avg_zero (hb : 0 < b) (hf : DifferentiableOn ℂ F (band b)) (h : Vertical F) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ Ioo (0:ℝ) r, EqOn (avg F a) 0 (band b) := by
  obtain ⟨c,r,hr,ht⟩ := patch_L1 hb hf h
  refine ⟨r,hr,fun a ha => uniform_unique (c := c) hb hr (avg_diff hf ha.1.le) ?_⟩
  intro ε hε
  filter_upwards [Ioo_mem_nhdsGT hb,ht.eventually (gt_mem_nhds hε)] with y hy hlim
  intro x hx
  rw [avg_value,intervalIntegral.integral_of_le (by linarith [ha.1])]
  refine lt_of_le_of_lt (norm_integral_le_integral_norm _) (lt_of_le_of_lt ?_ hlim)
  apply setIntegral_mono_set
    (ContinuousOn.integrableOn_compact isCompact_Icc (along hf hy).norm.continuousOn)
    (Eventually.of_forall fun t => norm_nonneg _)
  filter_upwards with u hu
  exact ⟨by linarith [hu.1,(abs_lt.mp hx).1],by linarith [hu.2,(abs_lt.mp hx).2,ha.2]⟩

end Strip
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Strip
open Complex

/-- Vanishing of all vertical limits, with no global growth assumption. -/
theorem vertical_unique {F : ℂ → ℂ} {b : ℝ} (hb : 0 < b)
    (hf : DifferentiableOn ℂ F (band b)) (h : Vertical F) : EqOn F 0 (band b) := by
  obtain ⟨r,hr,ha⟩ := avg_zero hb hf h
  obtain ⟨a,ha₁,ha₂⟩ := exists_between hr
  intro z hz
  let w := z - (a:ℂ)
  have hw : w ∈ band b := by simpa [band,w] using hz
  let g := fun t : ℝ => F (w+(t:ℂ))
  have hg : Continuous g := hf.continuousOn.comp_continuous
    (show Continuous (fun t : ℝ => w+(t:ℂ)) by fun_prop)
    (fun t => by simpa [band] using hw)
  have he : (fun t => ∫ u in (0:ℝ)..t, g u) =ᶠ[𝓝 a] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds ha₁ ha₂] with t ht using ha t ht hw
  have hd := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable (0:ℝ) a)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hh : g a = 0 := hd.unique ((hasDerivAt_const a (0:ℂ)).congr_of_eventuallyEq he)
  simpa only [g,w,sub_add_cancel,Pi.zero_apply] using hh

end Strip
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Tube
open Hierarchy Complex
variable {n : ℕ}

abbrev Tests (n : ℕ) := Fin n → SFun
def Small (f : Tests n) : Prop := ∀ i, HasCompactSupport (f i : Spacetime → ℂ)

lemma tensor_cont (f : Tests n) : Continuous (tensorTest f) :=
  continuous_finsetProd _ fun i _ =>
    (f i).continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin n => Spacetime) i)

lemma tensor_compact {f : Tests n} (h : Small f) : HasCompactSupport (tensorTest f) := by
  let K := {x : Fin n → Spacetime | ∀ i, x i ∈ tsupport (f i)}
  have hk : IsCompact K := isCompact_pi_infinite (s := fun i => tsupport (f i)) h
  apply HasCompactSupport.intro (hk.image (PiLp.continuous_toLp 2 (fun _ : Fin n => Spacetime)))
  intro x hx
  by_contra hn
  apply hx
  refine ⟨x.ofLp,fun i => subset_closure ?_,rfl⟩
  exact fun hi => hn (Finset.prod_eq_zero (Finset.mem_univ i) hi)

lemma tensor_int {f : Tests n} (h : Small f) {K : Points n → ℂ} (hc : Continuous K) :
    Integrable (fun x => K x * tensorTest f x) := by
  exact (hc.mul (tensor_cont f)).integrable_of_hasCompactSupport
    ((tensor_compact h).mul_left (f := K))

lemma small_shift {f : Tests n} (h : Small f) (a : Points n) :
    Small (fun i => Schwartz.shift (f i) (a i)) := by
  intro i
  exact (h i).comp_homeomorph (Homeomorph.subRight (a i))

lemma tensor_shift (f : Tests n) (a x : Points n) :
    tensorTest (fun i => Schwartz.shift (f i) (a i)) x = tensorTest f (x-a) := rfl

lemma tensor_subst (f : Tests n) (a : Points n) (K : Points n → ℂ) :
    (∫ x, K (x+a) * tensorTest f x) =
    ∫ x, K x * tensorTest (fun i => Schwartz.shift (f i) (a i)) x := by
  rw [← integral_add_right_eq_self (fun x => K x * tensorTest
    (fun i => Schwartz.shift (f i) (a i)) x) a]
  simp only [tensor_shift,add_sub_cancel_right]

end Tube
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Tube
open Hierarchy Complex
variable {n : ℕ}

lemma compact_unit (x : Spacetime) (b : ContDiffBump x) :
    ∃ f : SFun, HasCompactSupport (f : Spacetime → ℂ) ∧ ∀ z, f z = (b z:ℂ) := by
  let f := SchwartzMap.postcompCLM Complex.ofRealCLM
    (b.hasCompactSupport.toSchwartzMap b.contDiff)
  refine ⟨f,?_,fun _ => rfl⟩
  apply HasCompactSupport.intro (isCompact_closedBall x b.rOut)
  intro z hz
  change (b z:ℂ) = 0
  rw [b.zero_of_le_dist (le_of_not_ge hz),ofReal_zero]

theorem tensor_unique {K : Points n → ℂ} (hc : Continuous K)
    (h : ∀ f : Tests n, Small f → (∫ x, K x * tensorTest f x) = 0)
    (x : Points n) : K x = 0 := by
  by_contra hn
  let c := (K x)⁻¹
  have hp : 0 < (c*K x).re := by unfold c;rw [inv_mul_cancel₀ hn,one_re];exact one_pos
  have ht : Continuous (fun z : Fin n → Spacetime => (c*K (WithLp.toLp 2 z)).re) :=
    continuous_re.comp ((continuous_const (y := c)).mul (hc.comp (PiLp.continuous_toLp 2 _)))
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp
    ((ht.tendsto x.ofLp).eventually (lt_mem_nhds hp))
  let b := fun i : Fin n => (⟨r/2,r,half_pos hr,half_lt_self hr⟩ : ContDiffBump (x i))
  choose f hf hfb using fun i => compact_unit _ (b i)
  let P := fun y : Points n => ∏ i, b i (y i)
  have heq (y : Points n) : tensorTest f y = (P y:ℂ) := by
    simp only [tensorTest,hfb,P,ofReal_prod]
  let g := fun y : Points n => c * (K y * tensorTest f y)
  have hg (y : Points n) : (g y).re = (c*K y).re * P y := by
    unfold g
    rw [heq,← mul_assoc,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  have hpos : 0 ≤ (fun y => (g y).re) := by
    intro y
    change 0 ≤ (g y).re
    rw [hg]
    by_cases hy : dist y.ofLp x.ofLp < r
    · exact mul_nonneg (le_of_lt (he hy))
        (Finset.prod_nonneg fun i _ => (b i).nonneg)
    rw [dist_pi_lt_iff hr] at hy
    push Not at hy
    obtain ⟨i,hi⟩ := hy
    have hh : P y = 0 := Finset.prod_eq_zero (Finset.mem_univ i) ((b i).zero_of_le_dist hi)
    rw [hh,mul_zero]
  have hgx : (g x).re ≠ 0 := by
    rw [hg]
    exact (mul_pos hp (Finset.prod_pos fun i _ =>
      (b i).pos_of_mem_ball (mem_ball_self hr))).ne'
  have hg' : Continuous g := continuous_const.mul (hc.mul (tensor_cont f))
  have hi : Integrable g := (tensor_int hf hc).const_mul c
  have hh := integral_pos_of_integrable_nonneg_nonzero (continuous_re.comp hg') hi.re hpos hgx
  have hz : (∫ y, g y) = 0 := by unfold g;rw [integral_const_mul,h f hf,mul_zero]
  change 0 < ∫ y, RCLike.re (g y) at hh
  rw [integral_re hi,hz,map_zero] at hh
  exact lt_irrefl _ hh

end Tube
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Tube
open Hierarchy Complex
variable {n : ℕ}

abbrev Times (n : ℕ) := Fin n → ℂ
abbrev Places (n : ℕ) := Fin n → Space
abbrev Kernel (n : ℕ) := Times n → Places n → ℂ

def params (h : Fin n → ℝ) (z : ℂ) (x : Points n) : Times n :=
  fun i => (time (x i):ℂ) + (h i:ℂ)*z

lemma params_mem {h : Fin n → ℝ} (hh : StrictMono h) {z : ℂ} (hz : 0 < z.im)
    (x : Points n) : params h z x ∈ orderedTube n := by
  intro i j hij
  simpa [params] using mul_lt_mul_of_pos_right (hh hij) hz

lemma params_at (h : Fin n → ℝ) (y : ℝ) (x : Points n) :
    params h ((y:ℂ)*I) x = complexShift y h x := by
  ext1 i
  simp only [params,complexShift,ofReal_mul]
  ring

lemma open_times : IsOpen (orderedTube n) := by
  have he : orderedTube n = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j),
      {z : Times n | (z i).im < (z j).im} := by
    ext z
    simp [orderedTube,StrictMono]
  rw [he]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_lt (continuous_im.comp (continuous_apply i)) (continuous_im.comp (continuous_apply j))

lemma convex_times : Convex ℝ (orderedTube n) := by
  intro x hx y hy a b ha hb he i j hij
  have h1 := hx hij
  have h2 := hy hij
  simp only [Pi.add_apply,Pi.smul_apply,add_im,smul_im,smul_eq_mul]
  rcases ha.eq_or_lt with rfl|hp
  · rw [zero_add] at he
    simpa [he] using h2
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 hp)
    (mul_le_mul_of_nonneg_left h2.le hb)

/-- Propagation on a complex line inside the ordered tube from a short real interval. -/
lemma along_line {F : Times n → ℂ} (hf : DifferentiableOn ℂ F (orderedTube n))
    (p v : Times n) (hp : p ∈ orderedTube n)
    (h : ∀ᶠ t : ℝ in 𝓝 0, F (p + (t:ℂ) • v) = 0)
    (z : ℂ) (hz : p + z • v ∈ orderedTube n) : F (p + z • v) = 0 := by
  let L := fun a : ℂ => p + a • v
  let U := L ⁻¹' orderedTube n
  have hl : Differentiable ℂ L := by unfold L;fun_prop
  have ho : IsOpen U := open_times.preimage hl.continuous
  have hu : (0:ℂ) ∈ U := by change p + (0:ℂ) • v ∈ orderedTube n;simpa using hp
  have hc : Convex ℝ U := by
    intro a ha b hb r s hr hs he
    have hh := convex_times (show L a ∈ orderedTube n from ha) (show L b ∈ orderedTube n from hb)
      hr hs he
    change L (r • a + s • b) ∈ orderedTube n
    have eq : L (r • a + s • b) = r • L a + s • L b := by
      unfold L
      rw [add_smul,smul_assoc,smul_assoc,smul_add r,smul_add s]
      conv_lhs => lhs;rw [← one_smul ℝ p,← he,add_smul]
      abel
    exact eq.symm ▸ hh
  have hd : DifferentiableOn ℂ (F ∘ L) U := hf.comp hl.differentiableOn (fun _ hx => hx)
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [ofReal_zero] using
        (continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with t hp
    exact ofReal_ne_zero.mpr (ne_of_gt (show 0 < t from hp))
  have he : ∃ᶠ a in 𝓝[≠] (0:ℂ), (F ∘ L) a = 0 := by
    exact ht.frequently (h.filter_mono nhdsWithin_le_nhds).frequently
  exact (hd.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq
    analyticOnNhd_const hc.isPreconnected hu he hz

end Tube
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Tube
open Hierarchy Complex
variable {n : ℕ}

def imaginary (a : Fin n → ℝ) : Times n := fun i => (a i:ℂ)*I

lemma imaginary_mem {a : Fin n → ℝ} (ha : StrictMono a) : imaginary a ∈ orderedTube n := by
  intro i j hij
  simpa only [imaginary,mul_I_im,ofReal_re] using ha hij

lemma real_base {K : Kernel n} (hd : ∀ p, DifferentiableOn ℂ (fun z => K z p) (orderedTube n))
    {h : Fin n → ℝ} (hh : StrictMono h) {r : ℝ} (hr : 0 < r)
    (hz : ∀ x : Points n, K (complexShift r h x) (spatialPoints x) = 0)
    (z : Times n) (ha : z ∈ orderedTube n) (p : Places n) : K z p = 0 := by
  let x : Points n := WithLp.toLp 2 fun i => event (p i) (z i).re
  let a := complexShift r h x
  let v : Times n := fun i => ((z i).im - r*h i : ℝ)
  have he : a + I • v = z := by
    funext i
    change ↑(time (event (p i) (z i).re)) + ((r*h i:ℝ):ℂ)*I + I * ((↑((z i).im - r*h i)):ℂ) = _
    rw [event_time,ofReal_sub]
    linear_combination re_add_im (z i)
  have ha' : a ∈ orderedTube n := by
    unfold a
    rw [← params_at]
    exact params_mem hh (by simpa using hr) _
  have hx (t : ℝ) : K (a + (t:ℂ) • v) p = 0 := by
    let y : Points n := WithLp.toLp 2 fun i => event (p i) ((z i).re + t*((z i).im-r*h i))
    have hp : spatialPoints y = p := funext fun _ => event_spatial _ _
    have ht : a + (t:ℂ) • v = complexShift r h y := by
      funext i
      simp only [a,v,complexShift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,x,y,
        event_time,ofReal_add,ofReal_mul,ofReal_sub]
      ring
    rw [ht]
    exact hp ▸ hz y
  exact he ▸ along_line (hd p) a v ha' (Eventually.of_forall hx) I (by rwa [he])

lemma imaginary_base {F : Times n → ℂ} (hd : DifferentiableOn ℂ F (orderedTube n))
    {a : Fin n → ℝ} (ha : StrictMono a)
    (hh : ∀ᶠ u in 𝓝 a, F (imaginary u) = 0)
    (z : Times n) (hz : z ∈ orderedTube n) : F z = 0 := by
  have hi (v : Fin n → ℝ) (hv : StrictMono v) : F (imaginary v) = 0 := by
    let d := imaginary v - imaginary a
    have he : imaginary a + (1:ℂ) • d = imaginary v := by unfold d;rw [one_smul,add_sub_cancel]
    rw [← he]
    apply along_line hd _ _ (imaginary_mem ha) _ _ (by rw [he];exact imaginary_mem hv)
    have ht : Tendsto (fun t : ℝ => a + t • (v-a)) (𝓝 0) (𝓝 a) := by
      simpa using (show Continuous (fun t : ℝ => a + t • (v-a)) by fun_prop).tendsto 0
    filter_upwards [ht.eventually hh] with t ht'
    have h : imaginary a + (t:ℂ) • d = imaginary (a + t • (v-a)) := by
      funext i
      simp only [imaginary,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,d,
        ofReal_add,ofReal_mul,ofReal_sub]
      ring
    rwa [h]
  let b := fun i => (z i).im
  let c := fun i => (z i).re
  have he : imaginary b + (-I) • imaginary c = z := by
    funext i
    simp only [b,c,Pi.add_apply,Pi.smul_apply,smul_eq_mul,imaginary,neg_mul]
    rw [← mul_assoc I,mul_comm I,mul_assoc,I_mul_I,mul_neg_one,neg_neg,add_comm,re_add_im]
  have hb : StrictMono b := hz
  have ht : ∀ᶠ t : ℝ in 𝓝 0, StrictMono (b + t • c) := by
    have hh : ∀ i j : Fin n, ∀ᶠ t : ℝ in 𝓝 0, i < j → (b+t • c) i < (b+t • c) j := by
      intro i j
      by_cases h : i < j
      · have hc : Continuous (fun t : ℝ => (b+t • c) i - (b+t • c) j) := by fun_prop
        have h0 : (b+(0:ℝ) • c) i - (b+(0:ℝ) • c) j < 0 := by simpa using sub_neg.mpr (hb h)
        filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h0)] with t ht' using
          fun _ => sub_neg.mp ht'
      exact Eventually.of_forall fun _ h' => (h h').elim
    exact (eventually_all.mpr fun i => eventually_all.mpr (hh i)).mono
      (fun _ h _ _ hij => h _ _ hij)
  rw [← he]
  apply along_line hd _ _ (imaginary_mem hb) _ _ (by rwa [he])
  filter_upwards [ht] with t ht'
  have he' : imaginary b + (t:ℂ) • imaginary c = imaginary (b+t • c) := by
    funext i
    simp only [imaginary,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ofReal_add,ofReal_mul]
    ring
  rw [he']
  exact hi _ ht'

end Tube
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Tube
open Hierarchy Complex
variable {n : ℕ}

def sample (K : Kernel n) (h : Fin n → ℝ) (z : ℂ) (x : Points n) :=
  K (params h z x) (spatialPoints x)

def smear (K : Kernel n) (h : Fin n → ℝ) (f : Tests n) (z : ℂ) :=
  ∫ x, sample K h z x * tensorTest f x

structure Trace (h : Fin n → ℝ) (b : ℝ) (K : Kernel n) (W : Tests n → ℂ) : Prop where
  diff : ∀ p : Places n, DifferentiableOn ℂ (fun z => K z p) (orderedTube n)
  joint : ContinuousOn (uncurry (sample K h)) (Strip.band b ×ˢ univ)
  wall : ∀ f : Tests n, Small f → Tendsto (fun r : ℝ => smear K h f ((r:ℂ)*I))
    (𝓝[>] 0) (𝓝 (W f))

variable {h : Fin n → ℝ} {b : ℝ} {K : Kernel n} {W : Tests n → ℂ}

lemma Trace.cont (H : Trace h b K W) {z : ℂ} (hz : z ∈ Strip.band b) :
    Continuous (sample K h z) :=
  H.joint.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hz,mem_univ _⟩)

lemma Trace.integrable (H : Trace h b K W) {f : Tests n} (hf : Small f) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r < b →
      Integrable (fun x => sample K h ((r:ℂ)*I) x * tensorTest f x) := by
  filter_upwards [self_mem_nhdsWithin] with r hr
  intro hr'
  exact tensor_int hf (H.cont (by simpa [Strip.band] using
    (show 0 < r ∧ r < b from ⟨hr,hr'⟩)))

lemma Trace.hol (H : Trace h b K W) (hh : StrictMono h) {f : Tests n} (hf : Small f) :
    DifferentiableOn ℂ (smear K h f) (Strip.band b) := by
  let V := tsupport (tensorTest f)
  let A := fun z x => sample K h z x * tensorTest f x
  have he : smear K h f = fun z => ∫ x in V, A z x := by
    funext z
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) (f := A z) (fun x hx =>
      show A z x = 0 by unfold A;rw [image_eq_zero_of_notMem_tsupport hx,mul_zero])).symm
  rw [he]
  refine Strip.integral_diff (F := A) (Strip.band_open _) (tensor_compact hf)
    (H.joint.mul ((tensor_cont f).comp continuous_snd).continuousOn) ?_
  intro x
  have hd : Differentiable ℂ (fun z => params h z x) := by
    unfold params
    exact differentiable_pi.mpr fun i => by fun_prop
  exact ((H.diff (spatialPoints x)).comp hd.differentiableOn
    (fun z hz => params_mem hh hz.1 x)).mul_const _

lemma real_move (h : Fin n → ℝ) (a : ℝ) (z : ℂ) (f : Tests n) (K : Kernel n) :
    smear K h f ((a:ℂ)+z) = smear K h
      (fun i => Schwartz.shift (f i) (event 0 (h i*a))) z := by
  let v : Points n := WithLp.toLp 2 fun i => event 0 (h i*a)
  have he (x : Points n) : sample K h ((a:ℂ)+z) x = sample K h z (x+v) := by
    have hu : params h ((a:ℂ)+z) x = params h z (x+v) := by
      funext i
      change (time (x i):ℂ) + (h i:ℂ)*((a:ℂ)+z) =
        (time (x i + event 0 (h i*a)):ℂ) + (h i:ℂ)*z
      rw [time_add,event_time,ofReal_add,ofReal_mul]
      ring
    have hx : spatialPoints (x+v) = spatialPoints x := by
      funext i
      change spatial (x i + event 0 (h i*a)) = _
      rw [spatial_add,event_spatial,add_zero]
      rfl
    rw [sample,sample,hu,hx]
  unfold smear
  simp_rw [he]
  exact tensor_subst f v _

theorem Trace.unique (H : Trace h b K W) (hh : StrictMono h) (hb : 0 < b)
    (hw : ∀ f : Tests n, Small f → W f = 0)
    (z : Times n) (hz : z ∈ orderedTube n) (p : Places n) : K z p = 0 := by
  have hu (f : Tests n) (hf : Small f) : EqOn (smear K h f) 0 (Strip.band b) := by
    refine Strip.vertical_unique hb (H.hol hh hf) (fun x => ?_)
    let v : Points n := WithLp.toLp 2 fun i => event 0 (h i*x)
    have hs := small_shift hf v
    have ht := H.wall _ hs
    rw [hw _ hs] at ht
    exact ht.congr' (Eventually.of_forall fun y => (real_move h x ((y:ℂ)*I) f K).symm)
  obtain ⟨r,hr,hrb⟩ := exists_between hb
  have hr' : (r:ℂ)*I ∈ Strip.band b := by simpa [Strip.band] using And.intro hr hrb
  apply real_base H.diff hh hr _ z hz p
  intro x
  rw [← params_at]
  exact tensor_unique (H.cont hr') (fun f hf => hu f hf hr') x

end Tube
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Tube
open Hierarchy Complex
variable {n : ℕ}
variable {h : Fin n → ℝ} {b : ℝ} {K : Kernel n} {W : Tests n → ℂ}

lemma Trace.scale (H : Trace h b K W) (c : ℂ) :
    Trace h b (fun t p => c * K t p) (fun f => c * W f) := by
  refine ⟨fun p => (H.diff p).const_mul _,continuousOn_const.mul H.joint,fun f hf => ?_⟩
  apply (tendsto_const_nhds.mul (H.wall f hf)).congr'
  exact Eventually.of_forall fun r => by
    dsimp only [smear,sample]
    simp only [mul_assoc,integral_const_mul]

lemma Trace.plus {L : Kernel n} {V : Tests n → ℂ} (hb : 0 < b)
    (H : Trace h b K W) (G : Trace h b L V) :
    Trace h b (fun t p => K t p + L t p) (fun f => W f + V f) := by
  refine ⟨fun p => (H.diff p).add (G.diff p),H.joint.add G.joint,fun f hf => ?_⟩
  apply ((H.wall f hf).add (G.wall f hf)).congr'
  filter_upwards [H.integrable hf,G.integrable hf,Ioo_mem_nhdsGT hb] with r hk hl hr
  dsimp only [smear]
  rw [← integral_add (hk hr.2) (hl hr.2)]
  simp only [sample,add_mul]

lemma weighted_sum {ι : Type} (hb : 0 < b) (s : Finset ι) (D : ι → Kernel n)
    (V : ι → Tests n → ℂ) (hs : ∀ i, Trace h b (D i) (V i)) (c : ι → ℂ) :
    Trace h b (fun t p => ∑ i ∈ s, c i * D i t p) (fun f => ∑ i ∈ s, c i * V i f) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨fun _ => differentiableOn_const _,continuousOn_const,fun f _ => ?_⟩
    simp [smear,sample]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact Trace.plus hb ((hs a).scale _) ih

def slide (q : Spacetime) (K : Kernel n) : Kernel n :=
  fun t p => K t (fun i => p i + spatial q)
def shifted (q : Spacetime) (f : Tests n) : Tests n := fun i => Schwartz.shift (f i) q
def diag (n : ℕ) (q : Spacetime) : Points n := WithLp.toLp 2 fun _ => q

lemma slide_sample (q : Spacetime) (hq : time q = 0) (K : Kernel n) (h : Fin n → ℝ)
    (z : ℂ) (x : Points n) :
    sample (slide q K) h z x = sample K h z (x + diag n q) := by
  have he : params h z (x+diag n q) = params h z x := by
    funext i
    change (time (x i+q):ℂ) + _ = _
    rw [time_add,hq,add_zero]
    rfl
  rw [sample,sample,he]
  rfl

lemma Trace.slide_by (H : Trace h b K W) (q : Spacetime) (hq : time q = 0) :
    Trace h b (slide q K) (fun f => W (shifted q f)) := by
  refine ⟨fun p => H.diff _,?_,fun f hf => ?_⟩
  · have he : uncurry (sample (slide q K) h) =
        uncurry (sample K h) ∘ (fun p : ℂ × Points n => (p.1,p.2+diag n q)) :=
      funext fun _ => slide_sample q hq K h _ _
    rw [he]
    exact H.joint.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
      (fun p hp => ⟨hp.1,mem_univ _⟩)
  apply (H.wall _ (small_shift hf (diag n q))).congr'
  refine Eventually.of_forall fun r => ?_
  unfold smear
  simp_rw [slide_sample q hq]
  exact (tensor_subst f (diag n q) _).symm

end Tube
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Tube
open Hierarchy Complex
variable {n : ℕ}

open Polynomial

def sign (k j : ℕ) : ℂ := (-1 : ℂ)^(k-j) * (k.choose j : ℂ)
def delta (k m : ℕ) (f : ℕ → ℂ) := ∑ j ∈ Finset.range (k+1), sign k j * f (m*j)

lemma at_one {k : ℕ} (p : Polynomial ℂ) (h : p.natDegree ≤ k) :
    delta k 1 (fun j => p.eval (j:ℂ)) = p.coeff k * (k.factorial:ℂ) := by
  have he : delta k 1 (fun j => p.eval (j:ℂ)) =
      (fwdDiff (1:ℂ))^[k] p.eval 0 := by
    rw [fwdDiff_iter_eq_sum_shift]
    simp [delta,sign,zsmul_eq_mul,nsmul_eq_mul]
  rw [he]
  rcases h.eq_or_lt with rfl|hl
  · rw [p.fwdDiff_iter_degree_eq_factorial,coeff_natDegree,Pi.smul_apply,smul_eq_mul]
    rfl
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hl,coeff_eq_zero_of_natDegree_lt hl,
    Pi.zero_apply,zero_mul]

lemma power_delta {k m : ℕ} (hm : 0 < m) (p : Polynomial ℂ) (h : p.natDegree ≤ k) :
    delta k m (fun j => p.eval (j:ℂ)) = (m:ℂ)^k * (p.coeff k * (k.factorial:ℂ)) := by
  let q := C (m:ℂ) * X
  have hq : q.natDegree = 1 := natDegree_C_mul_X (m:ℂ) (by exact_mod_cast hm.ne')
  have hp : (p.comp q).natDegree = p.natDegree := by rw [natDegree_comp,hq,mul_one]
  have he : delta k m (fun j => p.eval (j:ℂ)) =
      delta k 1 (fun j => (p.comp q).eval (j:ℂ)) := by
    simp [delta,eval_comp,q]
  rw [he,at_one _ (hp.le.trans h)]
  rcases h.eq_or_lt with rfl|hl
  · rw [← hp,coeff_natDegree,hp,leadingCoeff_comp (by omega),coeff_natDegree]
    rw [show q.leadingCoeff = _ from leadingCoeff_C_mul_X (m:ℂ)]
    ring
  rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hl),coeff_eq_zero_of_natDegree_lt hl,
    zero_mul,mul_zero]

end Tube
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Tube
open Hierarchy Complex
variable {n : ℕ}
variable {h : Fin n → ℝ} {b : ℝ} {K : Kernel n} {W : Tests n → ℂ}

def offset (q : Spacetime) (j : ℕ) := -((j:ℝ) • q)

lemma offset_time {q : Spacetime} (hq : time q = 0) (j : ℕ) : time (offset q j) = 0 := by
  change -((j:ℝ)*time q) = 0
  rw [hq,mul_zero,neg_zero]

def trajectory (q : Spacetime) (K : Kernel n) (z : Times n) (p : Places n) (j : ℕ) :=
  slide (offset q j) K z p

def sequence (q : Spacetime) (W : Tests n → ℂ) (f : Tests n) (j : ℕ) :=
  W (shifted (offset q j) f)

def difference (q : Spacetime) (K : Kernel n) (m : ℕ) : Kernel n :=
  fun z p => delta n m (trajectory q K z p)

def top (q : Spacetime) (W : Tests n → ℂ) (m : ℕ) : Tests n → ℂ :=
  fun f => delta n m (sequence q W f)

lemma Trace.delta_of (H : Trace h b K W) (hb : 0 < b) {q : Spacetime} (hq : time q = 0)
    (m : ℕ) : Trace h b (difference q K m) (top q W m) :=
  weighted_sum hb (Finset.range (n+1)) (fun j => slide (offset q (m*j)) K)
    (fun j f => W (shifted (offset q (m*j)) f))
    (fun _ => H.slide_by _ (offset_time hq _)) (sign n)

theorem Trace.transport (H : Trace h b K W) (hh : StrictMono h) (hb : 0 < b)
    {q : Spacetime} (hq : time q = 0)
    (hw : ∀ f : Tests n, Small f → ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧
      ∀ j, sequence q W f j = P.eval (j:ℂ)) {m : ℕ} (hm : 0 < m)
    (z : Times n) (hz : z ∈ orderedTube n) (p : Places n) :
    difference q K m z p = (m:ℂ)^n * difference q K 1 z p := by
  have hc := Trace.plus hb (H.delta_of hb hq m) ((H.delta_of hb hq 1).scale (-((m:ℂ)^n)))
  have he : ∀ f : Tests n, Small f → top q W m f + (-((m:ℂ)^n)) * top q W 1 f = 0 := by
    intro f hf
    obtain ⟨P,hP,hp⟩ := hw f hf
    unfold top
    rw [funext hp,power_delta hm P hP,at_one P hP,neg_mul,add_neg_cancel]
  have hu := hc.unique hh hb he z hz p
  rwa [neg_mul,← sub_eq_add_neg,sub_eq_zero] at hu

end Tube
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Tube
open Hierarchy Complex
variable {n : ℕ}
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

lemma shift_star (f : SFun) (q : Spacetime) :
    Schwartz.shift (conjugateTest f) q = conjugateTest (Schwartz.shift f q) := by
  ext x
  rfl

lemma star_star_test (f : SFun) : conjugateTest (conjugateTest f) = f := by
  ext x
  exact star_star (f x)

lemma carry_field (q : Spacetime) (l : Obs T) (f : SFun) (x : domain T) :
    carry T hr q (T.theory.fields.field l f x) =
    T.theory.fields.field (move T q l) (Schwartz.shift f q) (carry T hr q x) :=
  carry_act T hr q [(l,f)] x

lemma carry_pair (q : Spacetime) (x y : domain T) :
    inner ℂ (carry T hr q x).val (carry T hr q y).val = inner ℂ x.val y.val := by
  rw [carry_val,carry_val,← T.theory.translationCompatibility]
  exact frame_inner T _ _ _

include hr

lemma move_star (q : Spacetime) (l : Obs T) : move T q (T.theory.adjointLabel l) =
    T.theory.adjointLabel (move T q l) := by
  have hc : Surjective (carry T hr q) := fun x =>
    ⟨carry T hr (-q) x,by rw [← carry_add,add_neg_cancel,carry_zero]⟩
  have hs : Surjective (fun f : SFun => Schwartz.shift (conjugateTest f) q) := by
    intro f
    refine ⟨conjugateTest (Schwartz.shift f (-q)),?_⟩
    dsimp only
    rw [star_star_test]
    ext x
    rw [Schwartz.shift_apply,Schwartz.shift_apply,sub_neg_eq_add,sub_add_cancel]
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨f,hf⟩ := hr.faithful _ hn
  obtain ⟨a,rfl⟩ := hs f
  apply hf
  apply LinearMap.ext
  intro y
  obtain ⟨v,rfl⟩ := hc y
  apply Subtype.ext
  rw [LinearMap.zero_apply,Submodule.coe_zero]
  suffices ∀ x : domain T, inner ℂ x.val
      (T.theory.fields.field (move T q (T.theory.adjointLabel l) -
        T.theory.adjointLabel (move T q l)) (Schwartz.shift (conjugateTest a) q)
        (carry T hr q v)).val = 0 from (inner_self_eq_zero (𝕜 := ℂ)).mp (this _)
  intro x
  obtain ⟨u,rfl⟩ := hc x
  rw [map_sub,LinearMap.sub_apply,LinearMap.sub_apply,Submodule.coe_sub,inner_sub_right,
    ← carry_field,carry_pair,← hr.wightman.w1.adjoint,shift_star,
    ← hr.wightman.w1.adjoint,← carry_field,carry_pair,sub_self]

theorem unipotent_first (l : Obs T) :
    ∃ k : ℕ, ∀ t : ℝ, ((path T (axis 0) t - 1)^k) l = 0 := by
  obtain ⟨k,hk⟩ := beam_unipotent T hr .plus l
  obtain ⟨j,hj⟩ := beam_unipotent T hr .minus l
  refine ⟨k+j,fun t => ?_⟩
  have he : t • axis 0 = (t/2) • plusRay + (-(t/2)) • minusRay := by
    rw [neg_smul,← sub_eq_add_neg,← smul_sub,ray_diff,smul_smul,div_mul_cancel₀ _ (by norm_num)]
  rw [path,he]
  exact move_sum T hr (hk (t/2)) (hj (-(t/2)))

end Tube
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Tube
open Hierarchy Complex
variable {n : ℕ}
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

def Pair (q : Spacetime) (a d : Obs T) : Prop :=
  move T q a = a + d ∧ move T q d = d

variable {q : Spacetime} {a d : Obs T}
include hr

lemma Pair.star (H : Pair T q a d) :
    Pair T q (T.theory.adjointLabel a) (T.theory.adjointLabel d) := by
  constructor
  · rw [move_star T hr,H.1,map_add]
  rw [move_star T hr,H.2]

lemma Pair.run (H : Pair T q a d) (j : ℕ) :
    move T ((j:ℝ) • q) a = a + (j:ℂ) • d := by
  induction j with
  | zero => simp [move_zero T hr]
  | succ j ih =>
    rw [Nat.cast_succ,add_comm (j:ℝ),add_smul,one_smul,move_add T hr,ih,
      map_add,map_smul,H.1,H.2,Nat.cast_succ,add_smul,one_smul]
    abel

lemma pair_of_moved {t : ℝ} (ha : move T (t • axis 0) a ≠ a) :
    ∃ b d, d ≠ 0 ∧ Pair T (t • axis 0) b d := by
  let A := move T (t • axis 0) - 1
  obtain ⟨k,hk⟩ := unipotent_first T hr a
  have hn : (A^k) a = 0 := hk t
  clear hk
  induction k with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at hn
    exact (ha (by rw [hn,map_zero])).elim
  | succ k ih =>
    by_cases hz : (A^k) a = 0
    · exact ih hz
    cases k with
    | zero =>
      rw [pow_one] at hn
      exact (ha (sub_eq_zero.mp hn)).elim
    | succ k =>
      rw [pow_succ',Module.End.mul_apply] at hn
      let d := (A^(k+1)) a
      refine ⟨(A^k) a,d,hz,?_,sub_eq_zero.mp hn⟩
      change _ = _ + (A^(k+1)) a
      rw [pow_succ',Module.End.mul_apply]
      simp only [A,LinearMap.sub_apply,Module.End.one_apply]
      abel

end Tube
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Tube
open Hierarchy Complex
variable {n : ℕ}
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

def word (a : Fin n → Obs T) (f : Tests n) : Word T :=
  List.ofFn fun i => (a i,f i)

def vacuum (a : Fin n → Obs T) (f : Tests n) :=
  inner ℂ T.theory.fields.vacuum.val (vec T (word T a f))

def affine (a d : Fin n → Obs T) (j : ℕ) (i : Fin n) : Obs T :=
  a i + (j:ℂ) • d i

open Polynomial in
lemma expand (L : domain T →ₗ[ℂ] ℂ) (a d : Fin n → Obs T) (f : Tests n) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧
    (∀ j, L (T.theory.fields.vector (word T (affine T a d j) f)) = P.eval (j:ℂ)) ∧
    P.coeff n = L (T.theory.fields.vector (word T d f)) := by
  induction n generalizing L with
  | zero =>
    exact ⟨Polynomial.C (L T.theory.fields.vacuum),le_of_eq (natDegree_C _),
      fun _ => eval_C.symm,coeff_C_zero⟩
  | succ n ih =>
    obtain ⟨P,hP,hp,ht⟩ := ih (L.comp (T.theory.fields.field (a 0) (f 0)))
      (Fin.tail a) (Fin.tail d) (Fin.tail f)
    obtain ⟨Q,hQ,hq,hu⟩ := ih (L.comp (T.theory.fields.field (d 0) (f 0)))
      (Fin.tail a) (Fin.tail d) (Fin.tail f)
    refine ⟨P+X*Q,(natDegree_add_le _ _).trans (max_le (by omega)
      (natDegree_mul_le.trans (by rw [natDegree_X];omega))),?_,?_⟩
    · intro j
      rw [eval_add,eval_mul,eval_X,← hp,← hq]
      unfold word
      rw [List.ofFn_succ,FieldSystem.vector]
      simp only [affine,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      rfl
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt (show P.natDegree < n+1 by omega),
      zero_add,coeff_X_mul,hu]
    unfold word
    rw [List.ofFn_succ (n := n)]
    rfl

variable {q : Spacetime} {a d : Fin n → Obs T}
include hr

lemma move_word (H : ∀ i, Pair T q (a i) (d i)) (f : Tests n) (j : ℕ) :
    moved T ((j:ℝ) • q) (word T a (shifted (offset q j) f)) = word T (affine T a d j) f := by
  rw [moved,word,List.map_ofFn,word]
  congr 1
  funext i
  simp only [comp_apply,Pair.run T hr (H i),affine,shifted,offset]
  congr 1
  ext x
  rw [Schwartz.shift_apply,Schwartz.shift_apply,sub_neg_eq_add,sub_add_cancel]

lemma expand_vacuum (H : ∀ i, Pair T q (a i) (d i)) (f : Tests n) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧
    (∀ j, sequence q (vacuum T a) f j = P.eval (j:ℂ)) ∧
    P.coeff n = vacuum T d f := by
  let L : domain T →ₗ[ℂ] ℂ :=
    (innerSL ℂ T.theory.fields.vacuum.val).toLinearMap.comp (domain T).subtype
  obtain ⟨P,hP,hp,ht⟩ := expand T L a d f
  refine ⟨P,hP,fun j => ?_,ht⟩
  rw [← hp j,← move_word T hr H,moved_eq,sequence,vacuum]
  change _ = inner ℂ T.theory.fields.vacuum.val (vec T (transform T _ _))
  rw [← transform_vec T hr]
  have he := frame_inner T (T.theory.poincare.pureTranslation ((j:ℝ) • q))
    T.theory.fields.vacuum.val (vec T (word T a (shifted (offset q j) f)))
  rw [hr.wightman.w2.vacuumInvariant] at he
  exact he.symm

lemma top_formula (H : ∀ i, Pair T q (a i) (d i)) (f : Tests n) :
    top q (vacuum T a) 1 f = vacuum T d f * (n.factorial:ℂ) := by
  obtain ⟨P,hP,hp,ht⟩ := expand_vacuum T hr H f
  rw [top,funext hp,at_one P hP,ht]

end Tube
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Tube
open Hierarchy Complex
variable {n : ℕ}
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

lemma rev_ofFn {α : Type} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn (fun i => f i.rev) := by
  apply List.ext_getElem (by simp)
  intro i h k
  rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev,List.length_ofFn]
  omega

def doubled (d : Fin n → Obs T) : Fin (n+n) → Obs T :=
  Fin.append (fun i : Fin n => T.theory.adjointLabel (d i.rev)) d

def mirrored (f : Tests n) : Tests (n+n) :=
  Fin.append (fun i : Fin n => conjugateTest (f i.rev)) f

def Near (f : Tests n) (x : Spacetime) (r : ℝ) : Prop :=
  ∀ i, tsupport (f i : Spacetime → ℂ) ⊆ closedBall x r

lemma Near.small {f : Tests n} {x : Spacetime} {r : ℝ} (h : Near f x r) : Small f :=
  fun i => (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _) (h i)

lemma Near.mirror {f : Tests n} {x : Spacetime} {r : ℝ} (h : Near f x r) :
    Near (mirrored f) x r := by
  intro i
  induction i using Fin.addCases with
  | left i =>
    rw [mirrored,Fin.append_left]
    apply Subset.trans _ (h i.rev)
    apply closure_mono
    intro x h'
    change star (f i.rev x) ≠ 0 at h'
    exact fun hx => h' (congrArg star hx |>.trans (star_zero ℂ))
  | right i =>
    rw [mirrored,Fin.append_right]
    exact h i

lemma double_word (a : Fin n → Obs T) (f : Tests n) :
    word T (doubled T a) (mirrored f) = reflected T (word T a f) ++ word T a f := by
  unfold word reflected
  rw [rev_ofFn,List.map_ofFn,← List.ofFn_fin_append]
  congr 1
  funext i
  induction i using Fin.addCases with
  | left i => simp only [doubled,mirrored,Fin.append_left,comp_apply]
  | right i => simp only [doubled,mirrored,Fin.append_right]

include hr

lemma double_pair {q : Spacetime} {a d : Fin n → Obs T} (H : ∀ i, Pair T q (a i) (d i)) :
    ∀ i, Pair T q (doubled T a i) (doubled T d i) := by
  intro i
  induction i using Fin.addCases with
  | left i =>
    rw [doubled,doubled,Fin.append_left,Fin.append_left]
    exact Pair.star T hr (H i.rev)
  | right i =>
    rw [doubled,doubled,Fin.append_right,Fin.append_right]
    exact H i

lemma double_vacuum (a : Fin n → Obs T) (f : Tests n) :
    vacuum T (doubled T a) (mirrored f) =
    inner ℂ (vec T (word T a f)) (vec T (word T a f)) := by
  rw [vacuum,double_word,reflected_inner T hr]

end Tube
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Tube
open Hierarchy Complex
variable {n : ℕ}
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

def Rich (d : Fin n → Obs T) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ x : Spacetime, ∃ f : Tests n, Near f x r ∧ vec T (word T d f) ≠ 0

def Detect (d : Fin n → Obs T) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ x : Spacetime, ∃ f : Tests n, Near f x r ∧ vacuum T d f ≠ 0

lemma Detect.rich {d : Fin n → Obs T} (h : Detect T d) : Rich T d := by
  intro r hr
  obtain ⟨x,f,hf,hn⟩ := h r hr
  exact ⟨x,f,hf,fun he => hn (by rw [vacuum,he,inner_zero_right])⟩

include hr

lemma single_rich {d : Obs T} (hd : d ≠ 0) : Rich T (fun _ : Fin 1 => d) := by
  intro r hr'
  by_contra! h
  apply hd
  apply observe_inj T hr
  rw [map_zero]
  funext p
  rw [observe_at,Pi.zero_apply]
  suffices (T.theory.fields.field d p.1 T.theory.fields.vacuum).val = 0 by
    rw [this,inner_zero_right]
  refine Schwartz.local_to_global (P := fun f =>
    (T.theory.fields.field d f T.theory.fields.vacuum).val = 0)
    hr' (by simp) (fun a b ha hb => ?_)
    (isClosed_eq (hr.wightman.w1.domain.tempered d _) continuous_const) ?_ _
  · rw [map_add,LinearMap.add_apply,Submodule.coe_add,ha,hb,add_zero]
  intro x a ha
  have he := h x (fun _ => a) (fun _ => ha)
  simpa only [word,List.ofFn_succ,List.ofFn_zero,vec,FieldSystem.vector] using he

lemma Rich.double {d : Fin n → Obs T} (h : Rich T d) : Detect T (doubled T d) := by
  intro r hr'
  obtain ⟨x,f,hf,hn⟩ := h r hr'
  refine ⟨x,mirrored f,hf.mirror,fun he => hn ((inner_self_eq_zero (𝕜 := ℂ)).mp ?_)⟩
  rw [← double_vacuum T hr,he]

lemma long_pairs {q : Spacetime} {a d : Obs T} (hd : d ≠ 0) (H : Pair T q a d)
    (k : ℕ) : ∃ n : ℕ, k < n ∧ ∃ a d : Fin n → Obs T,
    (∀ i, Pair T q (a i) (d i)) ∧ Detect T d := by
  induction k with
  | zero =>
    exact ⟨1+1,by omega,doubled T (fun _ : Fin 1 => a),doubled T (fun _ : Fin 1 => d),
      double_pair T hr (fun _ => H),Rich.double T hr (single_rich T hr hd)⟩
  | succ k ih =>
    obtain ⟨m,hm,v,w,h,g⟩ := ih
    exact ⟨m+m,by omega,doubled T v,doubled T w,double_pair T hr h,
      Rich.double T hr (Detect.rich T g)⟩

lemma top_ne {q : Spacetime} {a d : Fin n → Obs T} (H : ∀ i, Pair T q (a i) (d i))
    {f : Tests n} (hn : vacuum T d f ≠ 0) : top q (vacuum T a) 1 f ≠ 0 := by
  rw [top_formula T hr H]
  exact mul_ne_zero hn (by exact_mod_cast n.factorial_ne_zero)

lemma shifted_ne {q : Spacetime} {a d : Fin n → Obs T} (H : ∀ i, Pair T q (a i) (d i))
    (h : Detect T d) : ∃ f : Tests n, Small f ∧ vacuum T a f ≠ 0 := by
  obtain ⟨x,f,hf,hn⟩ := h 1 one_pos
  by_contra! hz
  apply top_ne T hr H hn
  unfold top delta
  apply Finset.sum_eq_zero
  intro j _
  have hu : Small (shifted (offset q (1*j)) f) := small_shift hf.small (diag n _)
  rw [sequence,hz _ hu,mul_zero]

end Tube
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Tube
open Hierarchy Complex
variable {n : ℕ}
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

def Regular : Prop :=
  ∀ (n : ℕ) (a : Fin n → T.Tag),
    (∃ f : Tests n, Small f ∧
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (a i).1 (a i).2) f ≠ 0) →
    ∃ (h : Fin n → ℝ) (b : ℝ), StrictMono h ∧ 0 < b ∧
      ContinuousOn (uncurry (sample (T.continuation a) h)) (Strip.band b ×ˢ univ)

def names (a : Fin n → Obs T) : Fin n → T.Tag := rep T hr ∘ a

lemma tags (a : Fin n → Obs T) :
    (fun i => T.toLabel (names T hr a i).1 (names T hr a i).2) = a :=
  funext (fun i => rep_val T hr (a i))

lemma trace_of (hR : Regular T) {q : Spacetime} {a d : Fin n → Obs T}
    (H : ∀ i, Pair T q (a i) (d i)) (hd : Detect T d) :
    ∃ (h : Fin n → ℝ) (b : ℝ), StrictMono h ∧ 0 < b ∧
      Trace h b (T.continuation (names T hr a)) (vacuum T a) := by
  obtain ⟨f,hf,hn⟩ := shifted_ne T hr H hd
  obtain ⟨h,b,hh,hb,hc⟩ := hR n (names T hr a) ⟨f,hf,by rw [tags];exact hn⟩
  refine ⟨h,b,hh,hb,hr.analytic _,hc,fun g _ => ?_⟩
  have hw := hr.boundary (names T hr a) h hh g
  rw [tags] at hw
  simp only [smear,sample,params_at]
  exact hw

end Tube
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Tube
open Hierarchy Complex
variable {n : ℕ}
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

include hr in
lemma no_extra (a : Fin n → T.Tag) (x : Points n) (hx : Injective x.ofLp)
    (b : Empty → T.Tag) (y : Empty → Spacetime)
    {k : ℕ} (hk : k = n) (slots : Fin k ≃ (Fin n ⊕ Empty)) :
    T.correlation (some T.selected) (Sum.elim a b ∘ slots)
      (WithLp.toLp 2 (Sum.elim x.ofLp y ∘ slots)) =
    T.correlation (some T.selected) a x := by
  subst k
  let σ := slots.trans (Equiv.sumEmpty (Fin n) Empty)
  have he {α : Type} (f : Fin n → α) (g : Empty → α) :
      Sum.elim f g ∘ slots = f ∘ σ := by
    funext j
    simp only [comp_apply,σ,Equiv.trans_apply]
    cases slots j with
    | inl => rfl
    | inr i => exact i.elim
  rw [he,he]
  exact hr.permutation _ a x hx σ

def Boxed (r : ℝ) (x : Points n) (o : Spacetime) :=
  Within r ((n:ℝ)+2) (1/2) x.ofLp o

def Controlled (a : Fin n → T.Tag) (r K M : ℝ) : Prop :=
  ∀ (x : Points n) (o : Spacetime), Boxed r x o → Injective x.ofLp →
    ‖T.correlation (some T.selected) a x‖ ≤ K +
    M * ∑ i : T.Channel 0, ‖euMap T hr (degreeZero T i) (spatial o,time o)‖

lemma grouped_origin (i : T.Channel 0) (o : Spacetime)
    (b : Empty → T.Tag) (y : Empty → Spacetime) :
    T.grouped (some T.selected) (fun _ : Unit => ⟨0,T.actor 0 i⟩) (fun _ => o) b y =
    euMap T hr (degreeZero T i) (spatial o,time o) := by
  have he := grouped_unit T hr ⟨0,T.actor 0 i⟩ (spatial o,time o) b y
  simp only [event_eq] at he
  exact he

theorem control (hop : T.OperatorProductExpansion) (a : Fin n → T.Tag) :
    ∃ r : ℝ, 0 < r ∧ ∃ K M, Controlled T hr a r K M := by
  let b : Empty → T.Tag := Empty.elim
  let y : Empty → Spacetime := Empty.elim
  let R := (n:ℝ)+2
  have hR : 0 ≤ R := by unfold R;positivity
  have rem := hop.remainder a b R (1/2) 1 1 hR (by norm_num) one_pos one_pos 0
  have bnd := eventually_all.mpr (hop.coefficients a R (1/2) 1 hR (by norm_num) one_pos 0)
  obtain ⟨r,⟨hrem,hbnd⟩,hrp⟩ := ((rem.and bnd).and self_mem_nhdsWithin).exists
  let K := r ^ ((0:ℝ) + 1 - T.weight a - 1)
  let M := r ^ ((0:ℝ) - T.weight a - 1)
  refine ⟨r,hrp,K,M,fun x o hu hx => ?_⟩
  have hy : Clear o y 1 := ⟨fun i => i.elim,fun i => i.elim⟩
  have H := hrem x.ofLp o y hu hy (some T.selected)
  rw [Fin.sum_univ_one] at H
  let c (i : T.Channel 0) := T.coefficient a 0 i x.ofLp o
  let S := ∑ i : T.Channel 0, c i * euMap T hr (degreeZero T i) (spatial o,time o)
  have he : T.grouped (some T.selected) a x.ofLp b y = T.correlation (some T.selected) a x :=
    no_extra T hr a x hx b y (by simp) _
  have H' : ‖T.correlation (some T.selected) a x - S‖ ≤ K := by
    simp only [Fin.val_zero,Nat.cast_zero] at H
    change ‖T.grouped _ a x.ofLp b y -
      ∑ i : T.Channel 0, c i * T.grouped (some T.selected)
        (fun _ : Unit => ⟨0,T.actor 0 i⟩) (fun _ => o) b y‖ ≤ K at H
    simp only [he,grouped_origin T hr] at H
    exact H
  refine (norm_le_norm_sub_add _ S).trans (add_le_add H' ?_)
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  have hi := hbnd i x.ofLp o hu
  rw [Nat.cast_zero] at hi
  exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)

end Tube
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Tube
open Hierarchy Complex
variable {n : ℕ}
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

def Cut (n : ℕ) : Prop :=
  ∀ (i : T.Channel 0) (t : ℝ), ((path T (axis 0) t - 1)^n) (degreeZero T i) = 0

def first (t : ℝ) := t • axis 0

lemma first_time (t : ℝ) : time (first t) = 0 := by
  change t * time (axis 0) = 0
  rw [axis_time,mul_zero]

include hr

theorem finite_cut : ∃ k : ℕ, ∀ n : ℕ, k < n → Cut T n := by
  choose N hN using fun i => unipotent_first T hr (degreeZero T i)
  refine ⟨Finset.univ.sup N,fun n hn i t => higher_zero (hN i t) ?_⟩
  exact (Finset.le_sup (f := N) (Finset.mem_univ _)).trans hn.le

lemma power_first (t : ℝ) (j m : ℕ) (l : Obs T) :
    (path T (axis 0) ((j:ℝ)*t)^m) l =
    move T (((m*j:ℕ):ℝ) • first t) l := by
  induction m with
  | zero => simp [move_zero T hr]
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply,ih,first,smul_smul,path,← move_add T hr,← add_smul,
      smul_smul,Nat.cast_mul,Nat.cast_mul,Nat.cast_succ,add_mul,one_mul,add_mul,
      add_comm ((j:ℝ)*t)]

lemma power_at (t : ℝ) (j m : ℕ) (l : Obs T) (o : Spacetime) :
    evalAt T hr (spatial o,time o) ((path T (axis 0) ((j:ℝ)*t)^m) l) =
    euMap T hr l (spatial (o+offset (first t) (m*j)),time (o+offset (first t) (m*j))) := by
  let q := ((m*j:ℕ):ℝ) • first t
  have ht : time q = 0 := by
    change ((m*j:ℕ):ℝ) * time (first t) = 0
    rw [first_time,mul_zero]
  have he : event (spatial q) 0 = q := by rw [← ht];exact event_eq _
  rw [power_first T hr,time_add,offset_time (first_time _),add_zero]
  change _ = euMap T hr l (spatial (o + -q),time o)
  rw [← sub_eq_add_neg,spatial_sub]
  have hk := kernel_shift T hr l (spatial q) (spatial o) (time o)
  rw [he] at hk
  exact hk

lemma zero_order (hn : Cut T n) (i : T.Channel 0) (t : ℝ) (j : ℕ) (o : Spacetime) :
    Tendsto (fun m : ℕ => ((m:ℝ)^n)⁻¹ *
      ‖euMap T hr (degreeZero T i)
        (spatial (o+offset (first t) (m*j)),time (o+offset (first t) (m*j)))‖) atTop (𝓝 0) := by
  have hu := leading_norm (path T (axis 0) ((j:ℝ)*t)) (degreeZero T i)
    (evalAt T hr (spatial o,time o)) (higher_zero (hn i _) (Nat.le_succ n))
  rw [hn,map_zero,norm_zero,mul_zero] at hu
  simp_rw [power_at T hr] at hu
  exact hu

end Tube
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Tube
open Hierarchy Complex
variable {n : ℕ}
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

variable {r K M : ℝ} {a : Fin n → T.Tag} {x : Points n} {o : Spacetime}

lemma Boxed.translate (h : Boxed r x o) (q : Spacetime) :
    Boxed r (x+diag n q) (o+q) := by
  constructor
  · intro i
    change ‖x i + q - (o+q)‖ ≤ _
    rw [add_sub_add_right_eq_sub]
    exact h.1 i
  intro i j hij
  change _ ≤ ‖x i + q - (x j + q)‖
  rw [add_sub_add_right_eq_sub]
  exact h.2 i j hij

lemma sorted_add (hx : StrictMono fun i => time (x i)) (q : Spacetime) :
    StrictMono fun i => time ((x + diag n q) i) := by
  intro i j hij
  change time (x i + q) < time (x j + q)
  rw [time_add,time_add]
  exact add_lt_add_left (hx hij) _

include hr in
lemma trajectory_value (a : Fin n → T.Tag) (hx : StrictMono fun i => time (x i))
    (t : ℝ) (j : ℕ) :
    trajectory (first t) (T.continuation a) (imaginaryTimes x) (spatialPoints x) j =
    T.correlation (some T.selected) a (x+diag n (offset (first t) j)) := by
  let q := offset (first t) j
  have he : imaginaryTimes (x+diag n q) = imaginaryTimes x := by
    funext i
    change (time (x i + q):ℂ)*I = (time (x i):ℂ)*I
    rw [time_add,show time q = 0 from offset_time (first_time _) _,add_zero]
  rw [← hr.root _ _ (sorted_add hx _),he]
  rfl

lemma scaled_decay (h : Controlled T hr a r K M) (hc : Cut T n) (hn : n ≠ 0)
    (hx : StrictMono fun i => time (x i)) (hb : Boxed r x o) (t : ℝ) (j : ℕ) :
    Tendsto (fun m : ℕ => ((m:ℂ)^n)⁻¹ *
      trajectory (first t) (T.continuation a) (imaginaryTimes x) (spatialPoints x) (m*j))
      atTop (𝓝 0) := by
  let R (m : ℕ) := ((m:ℝ)^n)⁻¹
  let q (m : ℕ) := offset (first t) (m*j)
  let V (i : T.Channel 0) (m : ℕ) := R m *
    ‖euMap T hr (degreeZero T i) (spatial (o+q m),time (o+q m))‖
  have hv : Tendsto (fun m => ∑ i, V i m) atTop (𝓝 0) := by
    simpa [V,R,q] using tendsto_finsetSum Finset.univ (fun i _ => zero_order T hr hc i t j o)
  have hr0 : Tendsto R atTop (𝓝 0) :=
    ((tendsto_pow_atTop hn).comp (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
  have hU := (hr0.mul_const K).add (hv.const_mul M)
  simp only [zero_mul,mul_zero,add_zero] at hU
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ hU)
  intro m
  have hi : Injective (x+diag n (q m)).ofLp :=
    fun _ _ he => (sorted_add hx (q m)).injective (congrArg time he)
  have he := h _ _ (hb.translate (q m)) hi
  rw [norm_mul,norm_inv,norm_pow,Complex.norm_natCast,trajectory_value T hr _ hx]
  simp only [V,← Finset.mul_sum]
  rw [mul_left_comm M,← mul_add]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end Tube
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Tube
open Hierarchy Complex
variable {n : ℕ}
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

variable {r K M : ℝ} {a : Fin n → T.Tag} {x : Points n} {o : Spacetime}

theorem difference_decay (h : Controlled T hr a r K M) (hc : Cut T n) (hn : n ≠ 0)
    (hx : StrictMono fun i => time (x i)) (hb : Boxed r x o) (t : ℝ) :
    Tendsto (fun m : ℕ => ((m:ℂ)^n)⁻¹ *
      difference (first t) (T.continuation a) m (imaginaryTimes x) (spatialPoints x))
      atTop (𝓝 0) := by
  let f := trajectory (first t) (T.continuation a) (imaginaryTimes x) (spatialPoints x)
  have he (j : ℕ) : Tendsto (fun m : ℕ => sign n j * (((m:ℂ)^n)⁻¹ * f (m*j)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (scaled_decay T hr h hc hn hx hb t j).const_mul (sign n j)
  have hu := tendsto_finsetSum (Finset.range (n+1)) (fun j _ => he j)
  simp only [Finset.sum_const_zero] at hu
  apply hu.congr'
  refine Eventually.of_forall fun m => ?_
  dsimp only [difference,delta]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

variable {h : Fin n → ℝ} {b : ℝ} {d v : Fin n → Obs T} {t : ℝ}

theorem zero_on_box (H : Trace h b (T.continuation (names T hr v)) (vacuum T v))
    (hh : StrictMono h) (hb : 0 < b) (hp : ∀ i, Pair T (first t) (v i) (d i))
    (hc : Cut T n) (hn : n ≠ 0) (ho : Controlled T hr (names T hr v) r K M)
    (hx : StrictMono fun i => time (x i)) (hu : Boxed r x o) :
    difference (first t) (T.continuation (names T hr v)) 1 (imaginaryTimes x) (spatialPoints x)
      = 0 := by
  have hw (f : Tests n) (_ : Small f) : ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧
      ∀ j, sequence (first t) (vacuum T v) f j = P.eval (j:ℂ) := by
    obtain ⟨p,hp',he,_⟩ := expand_vacuum T hr hp f
    exact ⟨p,hp',he⟩
  have hz : imaginaryTimes x ∈ orderedTube n := imaginary_mem hx
  have hl := difference_decay T hr ho hc hn hx hu t
  refine tendsto_nhds_unique ?_ hl
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [H.transport hh hb (first_time t) hw hm _ hz,inv_mul_cancel_left₀
    (pow_ne_zero n (by exact_mod_cast hm.ne' : (m:ℂ) ≠ 0))]

end Tube
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Tube
open Hierarchy Complex
variable {n : ℕ}
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

lemma split_sq (x : Spacetime) : ‖x‖^2 = ‖spatial x‖^2 + time x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,inner_space,sq]

lemma space_le (x : Spacetime) : ‖spatial x‖ ≤ ‖x‖ :=
  le_of_sq_le_sq (by rw [split_sq x];exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)

lemma time_le (x : Spacetime) : |time x| ≤ ‖x‖ :=
  (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le x timeAxis)

lemma spacetime_le (x : Spacetime) : ‖x‖ ≤ ‖spatial x‖ + |time x| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [split_sq,add_sq,sq_abs]
  linarith [show 0 ≤ 2*‖spatial x‖*|time x| by positivity]

def assemble (p : Places n) (u : Fin n → ℝ) : Points n :=
  WithLp.toLp 2 fun i => event (p i) (u i)

lemma assemble_time (p : Places n) (u : Fin n → ℝ) (i : Fin n) :
    time (assemble p u i) = u i := event_time _ _

lemma assemble_space (p : Places n) (u : Fin n → ℝ) (i : Fin n) :
    spatial (assemble p u i) = p i := event_spatial _ _

def clock (n : ℕ) (r : ℝ) : Fin n → ℝ := fun i => (i.val:ℝ)*r

lemma clock_mono {r : ℝ} (hr : 0 < r) : StrictMono (clock n r) :=
  fun _ _ h => mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hr

lemma heights {r : ℝ} (hr : 0 < r) : ∀ᶠ u in 𝓝 (clock n r),
    (∀ i, |u i| ≤ ((n:ℝ)+1)*r) ∧ (∀ i j, i < j → (1/2)*r ≤ u j - u i) := by
  have ha (i : Fin n) : ∀ᶠ u in 𝓝 (clock n r), |u i| ≤ ((n:ℝ)+1)*r := by
    have hh : |clock n r i| < ((n:ℝ)+1)*r := by
      rw [clock,abs_of_nonneg (by positivity)]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast i.isLt.trans (Nat.lt_succ_self _)) hr
    exact ((continuous_apply i).abs.continuousAt.eventually (gt_mem_nhds hh)).mono (fun _ h => le_of_lt h)
  have hb (i j : Fin n) : ∀ᶠ u in 𝓝 (clock n r), i < j → (1/2)*r ≤ u j - u i := by
    by_cases h : i < j
    · have h' : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from h)
      have hh : (1/2)*r < clock n r j - clock n r i := by
        unfold clock
        linarith [mul_le_mul_of_nonneg_right h' hr.le]
      have hv : Continuous (fun u : Fin n → ℝ => u j - u i) := by fun_prop
      exact (hv.continuousAt.eventually (lt_mem_nhds hh)).mono (fun _ he _ => le_of_lt he)
    exact Eventually.of_forall fun _ h' => (h h').elim
  exact (eventually_all.mpr ha).and (eventually_all.mpr fun i => eventually_all.mpr (hb i))

lemma boxes {r : ℝ} (hr : 0 < r) {p : Places n} {y : Space}
    (hp : ∀ i, ‖p i - y‖ ≤ r) :
    ∀ᶠ u in 𝓝 (clock n r), StrictMono (fun i => time (assemble p u i)) ∧
      Boxed r (assemble p u) (event y 0) := by
  filter_upwards [heights (n := n) hr] with u hu
  have hl (i j : Fin n) (h : i < j) : (1/2)*r ≤ ‖assemble p u i - assemble p u j‖ := by
    rw [norm_sub_rev]
    apply le_trans _ (time_le _)
    rw [time_sub,assemble_time,assemble_time]
    exact (hu.2 i j h).trans (le_abs_self _)
  refine ⟨fun i j h => ?_,fun i => ?_,fun i j h => ?_⟩
  · simp only [assemble_time]
    linarith [hu.2 i j h]
  · apply (spacetime_le _).trans
    rw [spatial_sub,time_sub,assemble_space,assemble_time,event_time,event_spatial,sub_zero]
    linarith [hp i,hu.1 i]
  rcases h.lt_or_gt with h|h
  · exact hl i j h
  rw [norm_sub_rev]
  exact hl j i h

end Tube
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Tube
open Hierarchy Complex
variable {n : ℕ}
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

variable {r K M : ℝ} {a d : Fin n → Obs T} {h : Fin n → ℝ} {b t : ℝ}

theorem zero_on_near (H : Trace h b (T.continuation (names T hr a)) (vacuum T a))
    (hh : StrictMono h) (hb : 0 < b) (hp : ∀ i, Pair T (first t) (a i) (d i))
    (hc : Cut T n) (hn : n ≠ 0) (ho : Controlled T hr (names T hr a) r K M)
    (hr' : 0 < r) {p : Places n} {y : Space} (hy : ∀ i, ‖p i - y‖ ≤ r)
    (z : Times n) (hz : z ∈ orderedTube n) :
    difference (first t) (T.continuation (names T hr a)) 1 z p = 0 := by
  refine imaginary_base ((H.delta_of hb (first_time t) 1).diff p) (clock_mono hr') ?_ _ hz
  filter_upwards [boxes hr' hy] with u hu
  have he : imaginaryTimes (assemble p u) = imaginary u := by
    funext i
    rw [imaginaryTimes,imaginary,assemble_time]
  have hs : spatialPoints (assemble p u) = p := funext (assemble_space p u)
  have ht := zero_on_box T hr H hh hb hp hc hn ho hu.1 hu.2
  rwa [he,hs] at ht

lemma near_tensor {f : Tests n} {o : Spacetime} (hf : Near f o r) (x : Points n)
    (hx : tensorTest f x ≠ 0) (i : Fin n) : ‖spatialPoints x i - spatial o‖ ≤ r := by
  have hh : f i (x i) ≠ 0 := by
    intro he
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) he)
  have ht := hf i (subset_tsupport _ (show x i ∈ support (f i) from hh))
  rw [mem_closedBall,dist_eq_norm] at ht
  change ‖spatial (x i) - spatial o‖ ≤ r
  rw [← spatial_sub]
  exact (space_le _).trans ht

theorem too_long (H : Trace h b (T.continuation (names T hr a)) (vacuum T a))
    (hh : StrictMono h) (hb : 0 < b) (hp : ∀ i, Pair T (first t) (a i) (d i))
    (hc : Cut T n) (hn : n ≠ 0) (ho : Controlled T hr (names T hr a) r K M)
    (hr' : 0 < r) : ¬ Detect T d := by
  intro hd
  obtain ⟨o,f,hf,hw⟩ := hd r hr'
  apply top_ne T hr hp hw
  have ht := (H.delta_of hb (first_time t) 1).wall f hf.small
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have he (x : Points n) :
      sample (difference (first t) (T.continuation (names T hr a)) 1) h ((s:ℂ)*I) x *
        tensorTest f x = 0 := by
    by_cases hx : tensorTest f x = 0
    · rw [hx,mul_zero]
    rw [sample,zero_on_near T hr H hh hb hp hc hn ho hr' (near_tensor hf x hx)
      _ (params_mem hh (by simpa using (show 0 < s from hs)) _),zero_mul]
  simp only [smear,he,integral_zero]

end Tube
end YMLocal
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
open YMWitness
open YMResonance
namespace YMLocal
open scoped SchwartzMap
namespace Tube
open Hierarchy Complex
variable {n : ℕ}
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

include hr

theorem first_fixed (hop : T.OperatorProductExpansion) (hR : Regular T)
    (t : ℝ) (l : Obs T) : move T (first t) l = l := by
  by_contra hn
  obtain ⟨a,d,hd,H⟩ := pair_of_moved T hr (t := t) (a := l) hn
  obtain ⟨k,hk⟩ := finite_cut T hr
  obtain ⟨m,hm,v,w,hp,hw⟩ := long_pairs T hr hd H k
  obtain ⟨h,b,hh,hb,ht⟩ := trace_of T hr hR hp hw
  obtain ⟨r,hr',K,M,hc⟩ := control T hr hop (names T hr v)
  exact too_long T hr ht hh hb hp (hk m hm) (by omega) hc hr' hw

lemma on_axes (h : ∀ t l, move T (first t) l = l) (i : Axis) (t : ℝ) (l : Obs T) :
    move T (t • axis i) l = l := by
  have hh : Bound T (axis 0) 1 := by
    intro u v
    rw [pow_one]
    exact sub_eq_zero.mpr (h u v)
  have he (v : Spacetime) (hv : Bound T v 1) (u : ℝ) :
      move T (u • v) l = l := by
    have hu := hv u l
    rw [pow_one] at hu
    exact sub_eq_zero.mp hu
  obtain ⟨P,hP,hP'⟩ := cycle_axes
  have h1 := bound_conjugate T hr hh P
  rw [hP] at h1
  have h2 := bound_conjugate T hr h1 P
  rw [hP'] at h2
  fin_cases i
  · exact h t l
  · exact he _ h1 t
  · exact he _ h2 t
  · obtain ⟨B,hB⟩ := boosted_axis
    have hu := bound_conjugate T hr hh B
    have ht : t • axis 3 = (4*t/3) • B.val.val (axis 0) + (-(5*t/3)) • axis 0 := by
      rw [hB]
      module
    change move T (t • axis 3) l = l
    rw [ht,move_add T hr,he _ hh,he _ hu]

/-- Pure translations act trivially on every label. Only words with some
nonzero compactly supported vacuum test require strip continuity. -/
theorem rigidity (hop : T.OperatorProductExpansion) (hR : Regular T)
    (q : Spacetime) (l : Obs T) :
    T.theory.poincare.onLabels (T.theory.poincare.pureTranslation q) l = l := by
  have he : q = q 0 • axis 0 + q 1 • axis 1 + q 2 • axis 2 + q 3 • axis 3 := by
    ext i
    fin_cases i <;> norm_num [axis,EuclideanSpace.single,PiLp.single_apply,Fin.ext_iff] <;> rfl
  change move T q l = l
  rw [he]
  simp only [move_add T hr,on_axes T hr (first_fixed T hr hop hR)]

end Tube
end YMLocal
end

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro g C T hr hop hR
  exact YMLocal.Tube.rigidity T hr hop hR
