import Mettapedia.QuantumTheory.YangMills.WilsonIncomingMixedResponse
import Mettapedia.QuantumTheory.YangMills.WilsonRootNoiseBirth
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalCenter
import Mettapedia.QuantumTheory.YangMills.WilsonExtractionResponse

/-!
# Signed large-field response of a Wilson plaquette

A patch insertion on the last eliminated field is observed at a retained
link. The signed response uses the full posterior, including the normalized
path kernels. The two independent bounds used below are local occupation
and spatial covariance under this same measure.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
open Finset MeasureTheory
open scoped Classical Topology Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonSignedPatch
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge WilsonMaxwellBlock
open SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedClassical SU2WilsonAveragedCurvature
open SU2WilsonAveragedFixedRoot SU2WilsonAveragedRegional SU2WilsonAveragedRooted
open SU2WilsonAveragedRootedHistory SU2WilsonAveragedRelativeEntropy SU2WilsonAveragedPaths
open SU2WilsonAveragedKernel SU2WilsonAveragedResolvent SU2WilsonAveragedFiniteEnergy
open WilsonHistoryCollarConcentration
open WilsonBoundaryScoreForcing (coarsestIndex)
open WilsonReplicaExterior WilsonReplicaChart WilsonReplicaPaths
open WilsonHistoryLocalConfinement (curvedHessianRate curvedRegularRadius)
open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open _root_.ProbabilityTheory (covariance)
open SU2WilsonAssembly.ScaleTwo.TreeGauge (plaquetteAction_referenceLift_le)
open SU2WilsonAssembly.Periodic (potential_one)

variable {n j : ℕ}

/-- The current field, in tree gauge, under the exact Haar history law. -/
def current (j : ℕ) (V : Field n) : C(NoiseConfig n j, Field (doubleIndex n)) :=
  ⟨fun w => coarsestField n j (fixedRootMap n j V w),
    (continuous_coarsestField n j).comp (continuous_fixedRootMap n V j)⟩

abbrev Face (n : ℕ) := Plaquette 4 (doubleIndex n)

def anchor (p : Face n) := halfLink (linkAt p 0)

def reads (p : Face n) (j : ℕ) : Finset (NoiseIndex n j) :=
  ((support p).biUnion (rootSupport n)).image (coarsestIndex n j)

lemma reads_card (p : Face n) (j : ℕ) : (reads p j).card ≤ 4 := by
  apply card_image_le.trans
  have h := card_biUnion_le_card_mul (support p) (rootSupport n) 1
    (fun e _ => card_rootSupport_le n e)
  simpa only [mul_one] using h.trans (by simpa only [mul_one] using card_support_le p)

private lemma current_origin (n j : ℕ) (i : RootIndex n) :
    origin n j (coarsestIndex n j i) = halfLink (rootLink n i) := by
  induction j with
  | zero =>
    change halfLink (SU2WilsonAveragedHaarFrames.freeEdge n i) = _
    rw [WilsonConditionalCenter.rootLink_eq_freeEdge]
  | succ j ih => exact ih

lemma local_action (p : Face n) (V : Field n) (x y : NoiseConfig n j)
    (h : ∀ i, dist (anchor p) (origin n j i) ≤ 4 → x i = y i) :
    plaquetteAction p (current j V x) = plaquetteAction p (current j V y) := by
  simp only [current, ContinuousMap.coe_mk, coarsest_fixedRootMap, plaquetteAction_apply]
  apply congrArg SU2WilsonBlockIntegration.potential
  apply congrArg holonomy
  funext k
  apply rootedSection_depends
  intro i hi
  apply h
  rw [current_origin, (mem_rootSupport _ _ _).mp hi]
  apply (dist_halfLink_le _ _).trans
  have hs (a : Fin 4) : linkAt p a ∈ support p := by simp [support]
  exact ((Metric.dist_le_diam_of_mem (support p).finite_toSet.isBounded
    (hs 0) (hs k)).trans (diam_support_le p)).trans (by norm_num)

lemma local_mean (l : Link 4 n) (V : Field n) (x y : NoiseConfig n j)
    (h : ∀ i, dist l (origin n j i) ≤ 4 → x i = y i) :
    mean (current j V x) l = mean (current j V y) l := by
  simp only [current, ContinuousMap.coe_mk, coarsest_fixedRootMap]
  apply mean_rootedSection_depends
  intro i hi
  obtain ⟨e, he, hi⟩ := mem_biUnion.mp hi
  apply h
  rw [current_origin, (mem_rootSupport _ _ _).mp hi, dist_comm]
  obtain ⟨b, _, hb⟩ := mem_biUnion.mp he
  rcases mem_insert.mp hb with rfl | hb
  · exact (cell_project_dist n 0 l b).trans (by norm_num)
  · rw [mem_singleton.mp hb]
    exact (cell_next_project_dist n 0 l b).trans (by norm_num)

/-- A face on a seam may see the curvature of the retained field. -/
theorem current_action_le (p : Face n) (V : Field n) (w : NoiseConfig n j) :
    plaquetteAction p (current j V w) ≤ 2 * plaquetteAction (lowerSite p.1,p.2) V +
      32 * selectedPotential (reads p j) w := by
  let U := current j V w
  let W := referenceLift V
  let a := holonomy (fun i => U (linkAt p i))
  let b := holonomy (fun i => W (linkAt p i))
  have hs : 0 ≤ selectedPotential (reads p j) w :=
    sum_nonneg fun _ _ => (potential_bounds _).1
  have he (k : Fin 4) : potential (U (linkAt p k) * (W (linkAt p k))⁻¹) ≤
      selectedPotential (reads p j) w := by
    let u : RootConfig n := fun i => w (coarsestIndex n j i)
    have hu : U = rootedSection n V u := coarsest_fixedRootMap n j V w
    rw [hu]
    by_cases h : (rootSupport n (linkAt p k)).Nonempty
    · obtain ⟨i, hi⟩ := h
      have hh := WilsonRootNoiseBirth.noise_rootLink n V u i
      rw [WilsonRootNoiseBirth.noise, show gaugeFix (rootedSection n V u) = rootedSection n V u
        from SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField n _ _,
        (mem_rootSupport _ _ _).mp hi] at hh
      change potential (_ * (referenceLift V _)⁻¹) ≤ _
      rw [hh]
      exact single_le_sum (f := fun a => potential (w a)) (fun _ _ => (potential_bounds _).1)
        (mem_image_of_mem _ (mem_biUnion.mpr ⟨linkAt p k, by simp [support], hi⟩))
    · have eq := rootedSection_depends n V (linkAt p k) u 1
        (fun i hi => (h ⟨i,hi⟩).elim)
      rw [eq, rootedSection_one]
      simpa only [W, mul_inv_cancel, potential_one] using hs
  have hp := seminorm_holonomy_sq_le (pairDifference length length_conjugate)
    (fun i => (U (linkAt p i), W (linkAt p i)))
  change length (a * b⁻¹)^2 ≤
    4 * ∑ i : Fin 4, length (U (linkAt p i) * (W (linkAt p i))⁻¹)^2 at hp
  simp only [length_sq_potential, ← mul_sum] at hp
  have ht := potential_mul_le (a * b⁻¹) b
  rw [inv_mul_cancel_right] at ht
  have hm := sum_le_sum (s := univ) (fun i _ => he i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hm
  have hr := plaquetteAction_referenceLift_le n V p
  rw [plaquetteAction_apply] at hr ⊢
  change potential b ≤ _ at hr
  change potential a ≤ _
  linarith only [hm,ht,hp,hr]

/-- The actual two-kernel case is j = 1. The source and mixing constants
are allowed to depend on this fixed history depth. -/
def source (j : ℕ) := curvedNoiseSourceRate 4 j

def rate (j : ℕ) := curvedChartRate 4 j / 384

def entropy (j : ℕ) (u : ℝ) := |2 * curvedShellBudget 4 j u 0 + 1|

def prefactor (j : ℕ) (r u : ℝ) :=
  |thermalCovarianceAmplitude 4 j r u| + 2 * (1 + Real.exp (32 * entropy j u))

/-- The cutoff b is in units of β times plaquette action. -/
def attenuation (j : ℕ) (u b : ℝ) := Real.exp (source j * (4*u-b) / 256)

theorem source_pos (j : ℕ) : 0 < source j :=
  curvedNoiseSourceRate_pos (by norm_num) _

theorem rate_pos (j : ℕ) : 0 < rate j := by
  unfold rate curvedChartRate
  positivity [WilsonHistoryLocalConfinement.curvedHessianRate_pos (by norm_num : (0:ℝ) < 4) j,
    WilsonWeightedHistoryHessian.rowBudget_pos]

/-- These are exactly the no-pin curved replica hypotheses at width 4β.
Only the plaquette condition mentions the retained field. -/
structure Regular (j : ℕ) (β r u θ : ℝ) (V : Field n) : Prop where
  beta : 0 < β
  radius : 0 < r
  chart : 3*r ≤ curvedRegularRadius 4 j
  budget : 0 ≤ u
  thermal : 4*(4194304 + 64 * Real.exp 2)/curvedHessianRate 4 j ≤ β
  connection : let a := curvedChartRate 4 j
               connectionThreshold 4 (a/32) (pathFlagBudget 4 j a (r^2/2) u) u 0 r j ≤ β
  nonneg : 0 ≤ θ
  small : θ ≤ curvedHessianRate 4 j/1728
  field : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ θ
  price : β * θ^2/2 ≤ u

variable {β r u θ b : ℝ} {V : Field n}

lemma Regular.action (h : Regular j β r u θ V) (p : Plaquette 4 n) :
    β * plaquetteAction p V ≤ u := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) (h.field p) 2
  rw [norm_quaternion_sub_one_sq] at hs
  rw [plaquetteAction_apply]
  linarith only [mul_le_mul_of_nonneg_left hs h.beta.le, h.price]

/-- A continuous local tag may grow exponentially in its own plaquette
energy. It must vanish below the specified action cutoff. -/
structure Omitted (j : ℕ) (β b : ℝ) (f : C(ℝ,ℝ)) : Prop where
  vanish : ∀ y, 0 ≤ y → y ≤ 2 → β*y < b → f y = 0
  growth : ∀ y, 0 ≤ y → y ≤ 2 → |f y| ≤ Real.exp (source j * (β*y) / 256)

def faceTag (p : Face n) (f : C(ℝ,ℝ)) : C(Field (doubleIndex n),ℝ) :=
  f.comp (plaquetteAction p)

def probe (l : Link 4 n) (g : C(ℍ,ℝ)) : C(Field (doubleIndex n),ℝ) :=
  g.comp ⟨fun U => mean U l, continuous_mean l⟩

/-- Root moment bound under the original posterior with the prescribed
curved retained field. No regularity event is imposed on the integral. -/
lemma fourth_le (h : Regular j β r u θ V)
    (S : Finset (NoiseIndex n j)) (hs : S.card ≤ 32)
    (F : C(NoiseConfig n j,ℝ))
    (hf : ∀ w, |F w| ≤ Real.exp (β * source j * selectedPotential S w / 4)) :
    (∫ w, (F w)^4 ∂fixedLaw n j β 4 V) ≤ Real.exp (32 * entropy j u) := by
  have hm := pinned_curved_local_exponential_moment (by norm_num : (0:ℝ) < 4) j
    h.beta h.budget (le_refl 0) n V h.action ∅ 1 (by simp) S
  rw [pinnedLaw_empty] at hm
  have hcard : (S.card:ℝ) ≤ 32 := by exact_mod_cast hs
  apply (integral_mono (integrable_continuous_fun _ (F.continuous.pow 4))
    (integrable_continuous_fun _ ((continuous_selectedPotential S).const_mul
      (β * source j)).rexp) (fun w => ?_)).trans
  · refine hm.trans (Real.exp_le_exp.mpr ?_)
    rw [mul_comm (32:ℝ)]
    exact mul_le_mul (le_abs_self _) hcard (by positivity) (abs_nonneg _)
  · change (F w)^4 ≤ Real.exp _
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hf w) 4
    rw [Even.pow_abs (by decide : Even 4), ← Real.exp_nat_mul] at hh
    exact hh.trans_eq (by congr 1; push_cast; ring)

lemma tag_fourth (h : Regular j β r u θ V) (p : Face n)
    {f : C(ℝ,ℝ)} (hf : Omitted j β b f) :
    (∫ w, ((attenuation j u b)⁻¹ * faceTag p f (current j V w))^4 ∂fixedLaw n j β 4 V) ≤
      Real.exp (32 * entropy j u) := by
  apply fourth_le h (reads p j) ((reads_card p j).trans (by norm_num))
    ((attenuation j u b)⁻¹ • (faceTag p f).comp (current j V))
  intro w
  let y := plaquetteAction p (current j V w)
  have hy : 0 ≤ y ∧ y ≤ 2 := by
    unfold y
    rw [plaquetteAction_apply]
    exact potential_bounds _
  change |(attenuation j u b)⁻¹ * f y| ≤ _
  by_cases hcut : β*y < b
  · rw [hf.vanish y hy.1 hy.2 hcut,mul_zero,abs_zero]
    exact Real.exp_nonneg _
  rw [abs_mul,attenuation,abs_of_pos (inv_pos.mpr (Real.exp_pos _)), ← Real.exp_neg]
  refine (mul_le_mul_of_nonneg_left (hf.growth y hy.1 hy.2) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have hi : β*y ≤ 2*u + 32*β*selectedPotential (reads p j) w := by
    have hh := mul_le_mul_of_nonneg_left (current_action_le p V w) h.beta.le
    dsimp only [y]
    linarith only [hh,h.action (lowerSite p.1,p.2)]
  have he : b + β*y - 4*u ≤ 64*β*selectedPotential (reads p j) w := by
    linarith only [hi, not_lt.mp hcut]
  linarith only [mul_le_mul_of_nonneg_left he (source_pos j).le]

/-- A probe reads the actual mean of all sixteen paths of one link.
The quadratic envelope is centered on that retained link. -/
def ProbeBound (j : ℕ) (β : ℝ) (v : SU2) (g : C(ℍ,ℝ)) : Prop :=
  ∀ q, ‖q‖ ≤ 1 → |g q| ≤ Real.exp (β * source j * ‖q - quaternion v‖^2 / 32)

lemma probe_fourth (h : Regular j β r u θ V) (l : Link 4 n)
    {g : C(ℍ,ℝ)} (hg : ProbeBound j β (V l) g) :
    (∫ w, (probe l g (current j V w))^4 ∂fixedLaw n j β 4 V) ≤
      Real.exp (32 * entropy j u) := by
  let S := (meanSupport n l).image (coarsestIndex n j)
  apply fourth_le h S (card_image_le.trans (card_meanSupport_le n l))
    ((probe l g).comp (current j V))
  intro w
  refine (hg (mean (current j V w) l) (norm_mean_le _ _)).trans (Real.exp_le_exp.mpr ?_)
  have hs : ‖mean (current j V w) l - quaternion (V l)‖^2 ≤ 8*selectedPotential S w := by
    simp only [current,ContinuousMap.coe_mk,coarsest_fixedRootMap,S,selectedPotential,
      sum_image (fun a _ b _ he => coarsestIndex_injective n j he)]
    exact WilsonIncomingMixedResponse.mean_rootedSection_chord_sq V l _
  linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg h.beta.le (source_pos j).le)]

/-- The factor on the right is fixed before the side length and all frames. -/
def price (j : ℕ) (r u b : ℝ) := attenuation j u b * prefactor j r u

theorem price_pos (j : ℕ) (r u b : ℝ) : 0 < price j r u b := by
  unfold price attenuation prefactor
  positivity

/-- Spatial decay of one signed insertion with its large-field price.
The incoming and outgoing factors can overlap or coincide. -/
theorem signed_patch (h : Regular j β r u θ V) (p : Face n) (l : Link 4 n)
    {f : C(ℝ,ℝ)} (hf : Omitted j β b f)
    {g : C(ℍ,ℝ)} (hg : ProbeBound j β (V l) g) :
    |covariance ((faceTag p f).comp (current j V)) ((probe l g).comp (current j V))
      (fixedLaw n j β 4 V)| ≤
        price j r u b * Real.exp (-rate j * dist (anchor p) l) := by
  let F := (faceTag p f).comp (current j V)
  let G := (probe l g).comp (current j V)
  let μ := fixedLaw n j β 4 V
  let P : Finset (NoiseIndex n j) := ∅
  let ξ : NoiseConfig n j := 1
  let a := attenuation j u b
  let M := Real.exp (32*entropy j u)
  have ha : 0 < a := Real.exp_pos _
  have hF : (∫ x, ((a⁻¹ • F) x)^4 ∂pinnedLaw n j β 4 V P ξ) ≤ M := by
    rw [show P = ∅ from rfl, pinnedLaw_empty]
    exact tag_fourth h p hf
  have hG : (∫ x, (G x)^4 ∂pinnedLaw n j β 4 V P ξ) ≤ M := by
    rw [show P = ∅ from rfl, pinnedLaw_empty]
    exact probe_fourth h l hg
  have hc := abs_covariance_curved_pinnedLaw_of_fourthMoment j
    (by norm_num : (0:ℝ) < 4) (by norm_num) h.radius h.chart h.budget (le_refl 0)
    h.thermal h.connection V h.nonneg h.small h.field h.price P ξ (by simp [P]) (by simp [P])
    (anchor p) l (a⁻¹ • F) G
    (fun x y e => congrArg (fun t => a⁻¹ * f t) (local_action p V x y e))
    (fun x y e => congrArg g (local_mean l V x y e)) (Real.exp_nonneg _) hF hG
  simp only [P, pinnedLaw_empty] at hc
  change |covariance (fun x => a⁻¹ * F x) G μ| ≤ _ at hc
  rw [_root_.ProbabilityTheory.covariance_const_mul_left, abs_mul,
    abs_of_pos (inv_pos.mpr ha), inv_mul_le_iff₀ ha] at hc
  apply hc.trans
  rw [price, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (add_le_add_left (le_abs_self _) _) (Real.exp_nonneg _)) ha.le

open WilsonIncomingMixedResponse (posteriorWeight outputScore)
open WilsonKernelOutputResponse (Frame)
open WilsonOrderedLie (rotateLink rotateLink_zero)

/-- Generated Wilson weight at the second step, before posterior normalization. -/
def posterior (β : ℝ) (V : Field n) :=
  posteriorWeight (4*β) (coupledDensity (doubleIndex n) 4 β) V

lemma posterior_rooted (β : ℝ) (V : Field n) (F : C(Field (doubleIndex n),ℝ))
    (hf : ∀ U, F (gaugeFix U) = F U) :
    WilsonBlockElimination.expectation volume (posterior β V) F =
      ∫ w, F (current 1 V w) ∂fixedLaw n 1 β 4 V := by
  have hw (U : Field (doubleIndex n)) : posterior β V (gaugeFix U) = posterior β V U := by
    change coarseDensity (doubleIndex n) (4*β) (wilsonDensity (doubleIndex n) β) (gaugeFix U) *
      SU2WilsonAveragedBlock.density n (4*β) (V,gaugeFix U) = _
    rw [SU2WilsonAveragedGauge.density_gaugeFix]
    rw [show coarseDensity (doubleIndex n) (4*β) (wilsonDensity (doubleIndex n) β) (gaugeFix U) =
      coarseDensity (doubleIndex n) (4*β) (wilsonDensity (doubleIndex n) β) U from
        SU2WilsonAveragedGauge.coarseDensity_gauge _ _ _
          (SU2WilsonAssembly.ScaleTwo.fineDensity_gauge (doubleIndex n) β) (coordinateGauge U) U]
    rfl
  have hn := integral_rootedSection n V (posterior β V * F) (fun U => by
    simp only [ContinuousMap.mul_apply,hw U,hf U])
  have hd := integral_rootedSection n V (posterior β V) hw
  simp only [ContinuousMap.mul_apply] at hn
  unfold WilsonBlockElimination.expectation
  rw [hn,hd]
  exact (coarsest_mark_two_steps n β 4 V F).symm

lemma covariance_rooted (β : ℝ) (V : Field n) (F G : C(Field (doubleIndex n),ℝ))
    (hf : ∀ U, F (gaugeFix U) = F U) (hg : ∀ U, G (gaugeFix U) = G U) :
    WilsonBlockElimination.covariance volume (posterior β V) F G =
      covariance (F.comp (current 1 V)) (G.comp (current 1 V)) (fixedLaw n 1 β 4 V) := by
  let μ := fixedLaw n 1 β 4 V
  have lp (A : C(NoiseConfig n 1,ℝ)) : MemLp A 2 μ :=
    MemLp.of_bound A.continuous.aestronglyMeasurable ‖A‖ (Filter.Eventually.of_forall A.norm_coe_le_norm)
  have hfg (U) : (F*G) (gaugeFix U) = (F*G) U := by
    simp only [ContinuousMap.mul_apply,hf U,hg U]
  rw [_root_.ProbabilityTheory.covariance_eq_sub (lp _) (lp _), WilsonBlockElimination.covariance,
    posterior_rooted β V (F*G) hfg, posterior_rooted β V F hf, posterior_rooted β V G hg]
  rfl

theorem face_gauge (p : Face n) (f : C(ℝ,ℝ)) (U : Field (doubleIndex n)) :
    faceTag p f (gaugeFix U) = faceTag p f U :=
  congrArg f (SU2WilsonAssembly.ScaleTwo.plaquetteAction_gauge p (coordinateGauge U) U)

/-- Signed response under the literal first generated Wilson prior and
the normalized second kernel, in physical link coordinates. -/
theorem signed_wilson (h : Regular 1 β r u θ V) (p : Face n) (l : Link 4 n)
    {f : C(ℝ,ℝ)} (hf : Omitted 1 β b f)
    {g : C(ℍ,ℝ)} (hg : ProbeBound 1 β (V l) g) :
    |WilsonBlockElimination.covariance volume (posterior β V) (faceTag p f) (probe l g)| ≤
      price 1 r u b * Real.exp (-rate 1 * dist (anchor p) l) := by
  rw [covariance_rooted β V _ _ (face_gauge p f)
    (fun U => congrArg g (SU2WilsonAveragedGauge.mean_gaugeFix U l))]
  exact signed_patch h p l hf hg

/-- Count all current faces, including all translations and orientations. -/
lemma sum_face_le (l : Link 4 n) {a : ℝ} (ha : 0 < a) :
    ∑ p : Face n, Real.exp (-a * dist (anchor p) l) ≤ 256 * exponentialVolumeBound 4 a := by
  let f (k : Link 4 n) := Real.exp (-a * dist k l)
  have h1 := sum_linkAt_weight_le (fun e => f (halfLink e)) (fun _ => Real.exp_nonneg _) 0
  have h2 := WilsonRootNoiseBirth.sum_coarseLink_le (n := n) univ f (fun _ => Real.exp_nonneg _)
  have h3 : ∑ k ∈ univ.image (@WilsonRootNoiseBirth.coarseLink n), f k ≤
      exponentialVolumeBound 4 a := by
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Real.exp_nonneg _)).trans
    simpa only [f,dist_comm l] using sum_exp_dist_le (n := n) (d := 4) (by decide) ha l
  have h4 : ∑ e : Link 4 (doubleIndex n), f (halfLink e) ≤ 16 * exponentialVolumeBound 4 a :=
    h2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
  exact h1.trans ((mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℝ) ≤ 4*4)).trans_eq (by ring))

/-- The β-normalized link score, as a function of its path mean. -/
def thermalScore (β : ℝ) (v : SU2) (a : Frame) : C(ℍ,ℝ) :=
  ⟨fun q => 4 * Real.sqrt β * pairing (a.1 * v) q, by unfold pairing; fun_prop⟩

def scoreSize (j : ℕ) := 4 * (1 + 32/source j)

lemma scoreSize_pos (j : ℕ) : 0 < scoreSize j := by
  unfold scoreSize
  positivity [source_pos j]

lemma thermalScore_estimate {σ : ℝ} (hσ : 0 < σ) (hβ : 0 ≤ β) (v : SU2) (a : Frame) :
    ∀ q : ℍ, |thermalScore β v a q| ≤ 4 * (1 + 32/σ) * Real.exp (β * σ * ‖q - quaternion v‖^2 / 32) := by
  intro q
  have ha : pairing (a.1*v) (quaternion v) = 0 := by
    rw [pairing_eq_re, ← SU2WilsonAveragedLinearization.quaternion_inv_star,
      ← quaternion_mul, mul_inv_cancel_right, ← scalar_eq_quaternion_re]
    exact a.2
  have ht : |pairing (a.1*v) q| ≤ ‖q - quaternion v‖ := by
    have hc := abs_pairing_le (a.1*v) (q - quaternion v)
    unfold pairing at ha hc ⊢
    rwa [inner_sub_right, ha, sub_zero] at hc
  change |4 * Real.sqrt β * pairing (a.1*v) q| ≤ _
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.sqrt β)]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  let t := Real.sqrt β * ‖q-quaternion v‖
  let z := β * σ * ‖q-quaternion v‖^2 / 32
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hid : t^2 = (32/σ) * z := by
    unfold t z
    rw [mul_pow,Real.sq_sqrt hβ]
    field_simp [hσ.ne']
  have hh : t ≤ (1+32/σ) * Real.exp z := by
    have h₀ : t ≤ 1 + t^2 := by nlinarith only [sq_nonneg (t-1/2)]
    rw [hid] at h₀
    exact h₀.trans ((show 1+32/σ*z ≤ (1+32/σ)*(z+1) by
      nlinarith only [hz, show 0 ≤ 32/σ by positivity]).trans
        (mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) (by positivity)))
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

lemma thermalScore_bound (j : ℕ) (hβ : 0 ≤ β) (v : SU2) (a : Frame) :
    ProbeBound j β v ((scoreSize j)⁻¹ • thermalScore β v a) := by
  intro q _
  rw [ContinuousMap.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr (scoreSize_pos _)), inv_mul_le_iff₀ (scoreSize_pos _)]
  exact thermalScore_estimate (source_pos j) hβ v a q

/-- A tag on the current plaquette observed under the exact second posterior. -/
def response (β : ℝ) (p : Face n) (f : C(ℝ,ℝ)) : C(Field n,ℝ) :=
  SU2WilsonAveragedBlock.project n (4*β) (coupledDensity (doubleIndex n) 4 β)
    (coarseDensity_pos _ _ _ (wilsonDensity_pos _ β)) (faceTag p f)

/-- Derivative of the signed response in thermal angle units. -/
def sensitivity (β : ℝ) (V : Field n) (p : Face n) (f : C(ℝ,ℝ)) (l : Link 4 n)
    (a : Frame) :=
  WilsonBlockElimination.covariance volume (posterior β V) (faceTag p f)
    (outputScore (4*Real.sqrt β) l a V)

theorem hasDerivAt_response (hβ : 0 < β) (V : Field n) (p : Face n) (f : C(ℝ,ℝ))
    (l : Link 4 n) (a : Frame) :
    HasDerivAt (fun t => response β p f (rotateLink l a (t / Real.sqrt β) V))
      (sensitivity β V p f l a) 0 := by
  have ht := WilsonIncomingMixedResponse.hasDerivAt_expectation_rotate (4*β)
    (coupledDensity (doubleIndex n) 4 β) (faceTag p f)
    (coarseDensity_pos _ _ _ (wilsonDensity_pos _ β)) V l a 0
  rw [rotateLink_zero] at ht
  have he : outputScore (4*β) l a V =
      (Real.sqrt β) • outputScore (4*Real.sqrt β) l a V := by
    ext x
    change 4*β*pairing _ _ = Real.sqrt β * (4*Real.sqrt β * pairing _ _)
    rw [show ∀ z : ℝ, Real.sqrt β * (4*Real.sqrt β*z) = 4*(Real.sqrt β)^2*z
      from fun _ => by ring, Real.sq_sqrt hβ.le]
  rw [he, ← one_smul ℝ (faceTag p f), WilsonBlockElimination.covariance_smul, one_mul] at ht
  have ht' := ht.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).div_const (Real.sqrt β)) (by simp)
  have hc : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  simp only [one_smul] at ht'
  rw [mul_comm (Real.sqrt β), mul_assoc, mul_one_div, div_self hc, mul_one] at ht'
  exact ht'

theorem sensitivity_le (h : Regular 1 β r u θ V) (p : Face n)
    {f : C(ℝ,ℝ)} (hf : Omitted 1 β b f) (l : Link 4 n) (a : Frame) :
    |sensitivity β V p f l a| ≤
      scoreSize 1 * price 1 r u b * Real.exp (-rate 1 * dist (anchor p) l) := by
  have hs := signed_wilson h p l hf (thermalScore_bound 1 h.beta.le (V l) a)
  have he : probe l ((scoreSize 1)⁻¹ • thermalScore β (V l) a) =
      (scoreSize 1)⁻¹ • outputScore (4*Real.sqrt β) l a V := rfl
  rw [he, ← one_smul ℝ (faceTag p f), WilsonBlockElimination.covariance_smul, one_mul,
    abs_mul, abs_of_pos (inv_pos.mpr (scoreSize_pos _)), inv_mul_le_iff₀ (scoreSize_pos _)] at hs
  rw [mul_assoc]
  exact hs

/-- All input faces in an output row. Every background and frame can
be chosen independently before summing the absolute derivatives. -/
theorem signed_row (l : Link 4 n) (V : Face n → Field n)
    (h : ∀ p, Regular 1 β r u θ (V p)) (f : Face n → C(ℝ,ℝ))
    (hf : ∀ p, Omitted 1 β b (f p)) (a : Face n → Frame) :
    (∑ p : Face n, Real.exp (rate 1/2 * dist (anchor p) l) *
        |sensitivity β (V p) p (f p) l (a p)|) ≤
      scoreSize 1 * price 1 r u b * (256 * exponentialVolumeBound 4 (rate 1/2)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_face_le l
    (by positivity [rate_pos 1] : 0 < rate 1/2)) (mul_nonneg (scoreSize_pos _).le (price_pos _ _ _ _).le))
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  apply (mul_le_mul_of_nonneg_left (sensitivity_le (h p) p (hf p) l (a p))
    (Real.exp_nonneg _)).trans_eq
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- The factor on the scaled tag is uniform in the volume. -/
def meanCost (j : ℕ) (u : ℝ) := 1 + Real.exp (32*entropy j u)

lemma mean_le_fourth {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (G : C(X,ℝ)) (ht : (∫ w, (G w)^4 ∂μ) ≤ Real.exp (32*entropy j u)) :
    |∫ w, G w ∂μ| ≤ meanCost j u := by
  have hi := integrable_continuous_fun μ (G.continuous.pow 4)
  refine (abs_integral_le_integral_abs).trans ((integral_mono
    (integrable_continuous_fun μ G.continuous.abs) ((integrable_const (1:ℝ)).add hi)
    (fun w => ?_)).trans ?_)
  · change |G w| ≤ 1 + G w ^ 4
    rw [← Even.pow_abs (by decide : Even 4)]
    nlinarith only [sq_nonneg (|G w| - 1), sq_nonneg (|G w|^2 - 1)]
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hi]
    simpa only [integral_const,probReal_univ,one_smul,meanCost,Pi.pow_apply] using
      (add_le_add_right ht 1)

theorem response_le (h : Regular 1 β r u θ V) (p : Face n)
    {f : C(ℝ,ℝ)} (hf : Omitted 1 β b f) :
    |response β p f V| ≤ attenuation 1 u b * meanCost 1 u := by
  let μ := fixedLaw n 1 β 4 V
  let a := attenuation 1 u b
  let F := (faceTag p f).comp (current 1 V)
  let G := a⁻¹ • F
  have ha : 0 < a := Real.exp_pos _
  have ht : (∫ w, (G w)^4 ∂μ) ≤ Real.exp (32*entropy 1 u) := tag_fourth h p hf
  have hs := mean_le_fourth μ G ht
  change |∫ w, a⁻¹ * F w ∂μ| ≤ _ at hs
  rw [integral_const_mul, abs_mul, abs_of_pos (inv_pos.mpr ha), inv_mul_le_iff₀ ha] at hs
  change |WilsonBlockElimination.expectation volume (posterior β V) (faceTag p f)| ≤ _
  rw [posterior_rooted β V _ (face_gauge p f)]
  exact hs

/-- Ratio of actual second marginals after multiplying the first marginal
by one plus a local insertion. Both kernel normalizations are unchanged. -/
def ratio (β : ℝ) (p : Face n) (f : C(ℝ,ℝ)) (V : Field n) : ℝ :=
  let W := coupledDensity (doubleIndex n) 4 β
  coarseDensity n (4*β) (W * (1 + faceTag p f)) V / coarseDensity n (4*β) W V

theorem ratio_eq (β : ℝ) (p : Face n) (f : C(ℝ,ℝ)) (V : Field n) :
    ratio β p f V = 1 + response β p f V := by
  let W := coupledDensity (doubleIndex n) 4 β
  let Z := posterior β V
  have hz : 0 < ∫ U, Z U :=
    coarseDensity_pos n (4*β) W (coarseDensity_pos _ _ _ (wilsonDensity_pos _ β)) V
  have he : coarseDensity n (4*β) (W * (1 + faceTag p f)) V =
      (∫ U, Z U) + (∫ U, Z U * faceTag p f U) := by
    have hi : Integrable (fun U => Z U * faceTag p f U) volume :=
      integrable_continuous_fun volume (Z.continuous.mul (faceTag p f).continuous)
    rw [← integral_add (integrable_continuous_fun volume Z.continuous) hi]
    apply integral_congr_ae
    apply ae_of_all
    intro U
    change W U * (1 + faceTag p f U) * density n (4*β) (V,U) =
      W U * density n (4*β) (V,U) + W U * density n (4*β) (V,U) * faceTag p f U
    ring
  change coarseDensity n (4*β) (W * (1 + faceTag p f)) V / (∫ U, Z U) = _
  rw [he,add_div,div_self hz.ne']
  rfl

/-- Sufficient threshold for any positive allowance. -/
def cutoff (j : ℕ) (u C q : ℝ) :=
  4*u + 256 / source j * Real.log (1 + |C| / q)

theorem spend (j : ℕ) (u C : ℝ) {q : ℝ} (hq : 0 < q)
    (hb : cutoff j u C q ≤ b) : attenuation j u b * C ≤ q := by
  have ha := source_pos j
  have hc : 0 < 1 + |C| / q := by positivity
  have h : attenuation j u b ≤ (1 + |C| / q)⁻¹ := by
    rw [attenuation, ← Real.exp_neg (Real.log _) |>.trans (congrArg Inv.inv (Real.exp_log hc)),
      Real.exp_le_exp]
    unfold cutoff at hb
    have hh := mul_le_mul_of_nonneg_left hb ha.le
    rw [mul_add, ← mul_assoc _ (256 / source j), mul_div_cancel₀ _ ha.ne'] at hh
    linarith
  apply (mul_le_mul_of_nonneg_left (le_abs_self C) (Real.exp_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans
  rw [inv_mul_le_iff₀ hc, add_mul, div_mul_cancel₀ _ hq.ne']
  linarith

theorem ratio_half (h : Regular 1 β r u θ V) (p : Face n)
    {f : C(ℝ,ℝ)} (hf : Omitted 1 β b f)
    (hb : cutoff 1 u (meanCost 1 u) (1/2) ≤ b) : 1/2 ≤ ratio β p f V := by
  have hs := (response_le h p hf).trans (spend 1 u _ (by norm_num) hb)
  rw [ratio_eq]
  linarith only [(abs_le.mp hs).1]

/-- The actual negative log change for one finite perturbation. -/
def logChange (β : ℝ) (p : Face n) (f : C(ℝ,ℝ)) (V : Field n) :=
  -Real.log (ratio β p f V)

def logScore (β : ℝ) (V : Field n) (p : Face n) (f : C(ℝ,ℝ)) (l : Link 4 n) (a : Frame) :=
  -(sensitivity β V p f l a / ratio β p f V)

theorem hasDerivAt_logChange (hβ : 0 < β) (V : Field n) (p : Face n) (f : C(ℝ,ℝ))
    (l : Link 4 n) (a : Frame) (hr : 0 < ratio β p f V) :
    HasDerivAt (fun t => logChange β p f (rotateLink l a (t / Real.sqrt β) V))
      (logScore β V p f l a) 0 := by
  have ht := (hasDerivAt_response hβ V p f l a).const_add 1
  have hi : HasDerivAt (fun t => ratio β p f (rotateLink l a (t / Real.sqrt β) V))
      (sensitivity β V p f l a) 0 := by simp only [ratio_eq]; exact ht
  have hd := (hi.log (by simpa only [zero_div,rotateLink_zero] using hr.ne')).neg
  simp only [zero_div,rotateLink_zero] at hd
  exact hd

def rowCost (r u : ℝ) :=
  2 * scoreSize 1 * prefactor 1 r u * (256 * exponentialVolumeBound 4 (rate 1/2))

/-- A common cutoff pays both for changing the normalization and for
the signed response of the finite changes. The row sums individual
single-face changes, each measured against the original generated law. -/
def rowCutoff (r u q : ℝ) :=
  max (cutoff 1 u (meanCost 1 u) (1/2)) (cutoff 1 u (rowCost r u) q)

theorem log_row {q : ℝ} (hq : 0 < q) (hb : rowCutoff r u q ≤ b) (l : Link 4 n)
    (V : Face n → Field n) (h : ∀ p, Regular 1 β r u θ (V p))
    (f : Face n → C(ℝ,ℝ)) (hf : ∀ p, Omitted 1 β b (f p)) (a : Face n → Frame) :
    (∑ p : Face n, Real.exp (rate 1/2 * dist (anchor p) l) *
        |logScore β (V p) p (f p) l (a p)|) ≤ q := by
  obtain ⟨hb₁,hb₂⟩ := max_le_iff.mp hb
  refine le_trans ?_ (spend 1 u _ hq hb₂)
  have he := mul_le_mul_of_nonneg_left (signed_row l V h f hf a) (by norm_num : (0:ℝ) ≤ 2)
  refine le_trans ?_ (he.trans_eq (by unfold price rowCost; ring))
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  have hp := ratio_half (h p) p (hf p) hb₁
  have ht : 0 < ratio β p (f p) (V p) := by linarith
  rw [logScore,abs_neg,abs_div,abs_of_pos ht,mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  rw [div_le_iff₀ ht, mul_right_comm]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)

/-- A nonzero omitted tag whenever the cutoff leaves one thermal
unit of action below the antipode. -/
def ramp (β b : ℝ) : C(ℝ,ℝ) :=
  ⟨fun y => min 1 (max 0 (β*y-b)), by fun_prop⟩

theorem ramp_omitted (j : ℕ) (hβ : 0 ≤ β) (b : ℝ) : Omitted j β b (ramp β b) where
  vanish y _ _ hy := by simp [ramp, max_eq_left (sub_nonpos.mpr hy.le)]
  growth y hy _ := by
    change |min 1 (max 0 (β*y-b))| ≤ _
    rw [abs_of_nonneg (le_min (by norm_num) (le_max_left _ _))]
    exact (min_le_left _ _).trans (Real.one_le_exp (by positivity [source_pos j]))

theorem ramp_at_two (hb : b + 1 ≤ 2*β) : ramp β b 2 = 1 := by
  have h : min 1 (max 0 (β * 2 - b)) = 1 :=
    min_eq_left (le_max_of_le_right (by linarith))
  exact h


/-- A finite action tilt. Only its positive part needs an upper bound. -/
def insertion (F : C(ℝ,ℝ)) (t : ℝ) : C(ℝ,ℝ) :=
  ⟨fun y => Real.exp ((1-t)*F y) - 1, by fun_prop⟩

theorem insertion_omitted {F : C(ℝ,ℝ)} (hβ : 0 ≤ β) {t : ℝ}
    (hz : ∀ y, 0 ≤ y → y ≤ 2 → β*y < b → F y = 0)
    (hg : ∀ y, 0 ≤ y → y ≤ 2 → (1-t)*F y ≤ source j * (β*y) / 256) :
    Omitted j β b (insertion F t) where
  vanish y hy hy' hk := by simp [insertion,hz y hy hy' hk]
  growth y hy hy' := by
    have hu : 0 ≤ source j * (β*y) / 256 := by positivity [source_pos j]
    have hs := Real.exp_le_exp.mpr (hg y hy hy')
    change |Real.exp ((1-t)*F y) - 1| ≤ _
    exact abs_le.mpr ⟨by linarith only [Real.exp_pos ((1-t)*F y), Real.one_le_exp hu],
      by linarith only [hs]⟩

theorem ratio_tilt (β : ℝ) (p : Face n) (F : C(ℝ,ℝ)) (t : ℝ) (V : Field n) :
    let W := coupledDensity (doubleIndex n) 4 β
    ratio β p (insertion F t) V =
      coarseDensity n (4*β) (WilsonExtractionResponse.tilt W (faceTag p F) t) V /
        coarseDensity n (4*β) W V := by
  intro W
  have he : W * (1 + faceTag p (insertion F t)) =
      WilsonExtractionResponse.tilt W (faceTag p F) t := by
    ext x
    simp [faceTag,insertion,WilsonExtractionResponse.tilt]
  unfold ratio
  dsimp only
  rw [show coupledDensity (doubleIndex n) 4 β = W from rfl,he]

section Marginal
open WilsonBlockElimination (normalizedLaw integral_normalizedLaw isProbabilityMeasure_normalizedLaw
  partition_pos)

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

private lemma jensen (F : C(X,ℝ)) :
    Real.exp (∫ x, F x ∂μ) ≤ ∫ x, Real.exp (F x) ∂μ :=
  convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun _ => Set.mem_univ _))
    (integrable_continuous_fun μ F.continuous) (integrable_continuous_fun μ (Real.continuous_exp.comp F.continuous))

/-- The scaled kernel weight W at identity retention. E is the squared
chord of the center from one and Y a transverse component. The partition
lower bound and the weighted upper bound use the same reference law. -/
theorem marginal_moment {s D : ℝ} (W E Y : C(X,ℝ))
    (hl : ∀ x, Real.exp (-7*s*E x) / 8 ≤ W x)
    (hu : ∀ x, W x * Real.exp (s * (Y x)^2/4) ≤ 32)
    (he : s * (∫ x, E x ∂μ) ≤ D) :
    (∫ x, Real.exp (s * (Y x)^2/4) ∂normalizedLaw μ W) ≤ Real.exp (7*D+Real.log 256) := by
  have hw (x) : 0 < W x := lt_of_lt_of_le (by positivity) (hl x)
  have hc := jensen μ ⟨fun x => -7*s*E x,by fun_prop⟩
  simp only [ContinuousMap.coe_mk,integral_const_mul] at hc
  have hZ : Real.exp (-7*D)/8 ≤ ∫ x, W x ∂μ := by
    refine le_trans ?_ (integral_mono (integrable_continuous_fun μ (by fun_prop))
      (integrable_continuous_fun μ W.continuous) hl)
    rw [integral_div]
    exact div_le_div_of_nonneg_right ((Real.exp_le_exp.mpr (by linarith only [he])).trans hc)
      (by norm_num)
  have ht := integral_mono (integrable_continuous_fun μ (by fun_prop)) (integrable_const _) hu
  rw [integral_const,probReal_univ,one_smul] at ht
  rw [show (∫ x, Real.exp (s * (Y x)^2/4) ∂normalizedLaw μ W) = _ from
    integral_normalizedLaw μ W hw ⟨fun x => Real.exp (s * (Y x)^2/4),by fun_prop⟩]
  unfold WilsonBlockElimination.expectation
  rw [div_le_iff₀ (partition_pos μ W hw)]
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hZ (Real.exp_nonneg _)))
  rw [Real.exp_add,Real.exp_log (by norm_num),neg_mul,Real.exp_neg]
  field_simp
  norm_num

/-- After subtracting the first Taylor coefficient in y, only the
transverse variance can increase the action. The scalar component X₀
cancels exactly. The transverse coefficient a can have either sign. -/
theorem marginal_upper {s L y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) (a : ℝ) (X₀ Y : C(X,ℝ))
    (hz : (∫ x, Y x ∂μ) = 0)
    (hm : (∫ x, Real.exp (s * (Y x)^2/4) ∂μ) ≤ Real.exp L) :
    -Real.log (∫ x, Real.exp ((-s*y)*X₀ x + a*Y x) ∂μ)
      - (s*(∫ x, X₀ x ∂μ) - s^2*(∫ x, (Y x)^2 ∂μ))*y ≤ 4*L*(s*y) := by
  have hc := jensen μ ⟨fun x => s*(Y x)^2/4,by fun_prop⟩
  have hd := Real.exp_le_exp.mp (hc.trans hm)
  simp only [ContinuousMap.coe_mk,integral_div,integral_const_mul] at hd
  have hj := jensen μ ⟨fun x => (-s*y)*X₀ x + a*Y x,by fun_prop⟩
  simp only [ContinuousMap.coe_mk] at hj
  have hl := Real.log_le_log (Real.exp_pos _) hj
  rw [Real.log_exp,integral_add ((integrable_continuous_fun μ X₀.continuous).const_mul _)
    ((integrable_continuous_fun μ Y.continuous).const_mul _),integral_const_mul,
    integral_const_mul,hz,mul_zero,add_zero] at hl
  linarith only [hl,mul_le_mul_of_nonneg_left hd (mul_nonneg hs hy)]

/-- For a signed linear insertion the lower tail is also needed.
Here t is the transverse coordinate of the unit test quaternion. -/
theorem marginal_lower {s L y t : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) (ht : t^2 ≤ 2*y)
    (X₀ Y : C(X,ℝ)) (hx : ∀ x, |X₀ x| ≤ 1)
    (hm : (∫ x, Real.exp (s * (Y x)^2/4) ∂μ) ≤ Real.exp L) :
    -(4*s*y + L) ≤ -Real.log (∫ x, Real.exp ((-s*y)*X₀ x + s*t*Y x) ∂μ)
      - (s*(∫ x, X₀ x ∂μ) - s^2*(∫ x, (Y x)^2 ∂μ))*y := by
  let Z := ∫ x, Real.exp ((-s*y)*X₀ x + s*t*Y x) ∂μ
  have hp : 0 < Z := (Real.exp_pos _).trans_le
    (jensen μ ⟨fun x => (-s*y)*X₀ x + s*t*Y x,by fun_prop⟩)
  have he : Z ≤ Real.exp (3*s*y+L) := by
    rw [Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _))
    rw [← integral_const_mul]
    refine integral_mono (integrable_continuous_fun μ (by fun_prop))
      (integrable_continuous_fun μ (by fun_prop)) (fun x => ?_)
    rw [← Real.exp_add,Real.exp_le_exp]
    have h := (abs_le.mp (hx x)).1
    have hh : t*Y x ≤ 2*y+(Y x)^2/4 := by nlinarith only [ht,sq_nonneg (t-Y x/2)]
    linarith only [mul_le_mul_of_nonneg_left hh hs,mul_le_mul_of_nonneg_left h (mul_nonneg hs hy)]
  have hu := Real.log_le_log hp he
  rw [Real.log_exp] at hu
  have hv : (∫ x, X₀ x ∂μ) ≤ 1 := by
    have hh := integral_mono (integrable_continuous_fun μ X₀.continuous) (integrable_const 1)
      (fun x => (abs_le.mp (hx x)).2)
    simpa using hh
  have hw : 0 ≤ s^2*(∫ x, (Y x)^2 ∂μ)*y := mul_nonneg (mul_nonneg (sq_nonneg _)
    (integral_nonneg (fun _ => sq_nonneg _))) hy
  unfold Z at hu
  linarith only [hu,hw,mul_le_mul_of_nonneg_left hv (mul_nonneg hs hy)]

end Marginal

end Mettapedia.QuantumTheory.YangMills.WilsonSignedPatch
