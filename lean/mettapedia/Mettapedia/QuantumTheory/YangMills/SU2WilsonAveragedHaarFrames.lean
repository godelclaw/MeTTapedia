import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFixedRoot
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFlat
/-!
# Exact independent Haar coordinates at compatible flat backgrounds

Any flat background family with its actual ordered coarse products admits
compatible gauge frames mapping the canonical reference history to it.
At every finite level, the independent free group variables transform by
fixed component conjugations. Their actual product Haar measure is preserved,
and the complete normalized history cost is unchanged, including all
parent-child kernels and their finite-parameter normalizers.

The resulting free-link chart is exact at arbitrary group perturbations.
Constant Cartan families with explicit successive square roots are actual
instances. Each logarithmic variable rotates by the corresponding adjoint
isometry of three-dimensional Euclidean space, preserving its Lebesgue
measure and then the product measure. The true tangent partition therefore
agrees exactly with the canonical history partition.

This removes a coordinate Jacobian premise. It does not identify a Fourier
or Schur determinant, establish its sign, or assert a volume-uniform relative
finite-temperature error. The tangent is half the actual joint Hessian.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarFrames
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge WilsonMaxwellBlock
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedPaths SU2WilsonAveragedClassical SU2WilsonAveragedKernel
open SU2WilsonAveragedBlock SU2WilsonAveragedLaplace SU2WilsonAveragedRooted
open SU2WilsonAveragedRootedHistory SU2WilsonAveragedHaarHistory SU2WilsonAveragedFixedRoot

lemma gaugeAct_comp {n : ℕ} (g h : Site 4 n → SU2) (U : Field n) :
    WilsonDyadicGeometry.gaugeAct (g*h) U=WilsonDyadicGeometry.gaugeAct g (WilsonDyadicGeometry.gaugeAct h U) := by
  funext l
  simp only [WilsonDyadicGeometry.gaugeAct,Pi.mul_apply]
  group

lemma gaugeAct_inv_cancel {n : ℕ} (g : Site 4 n → SU2) (U : Field n) :
    WilsonDyadicGeometry.gaugeAct g⁻¹ (WilsonDyadicGeometry.gaugeAct g U)=U := by
  funext l
  simp only [WilsonDyadicGeometry.gaugeAct,Pi.inv_apply]
  group

/-- A fixed fine frame compatible with the supplied parent frame. -/
def extendFrame {n : ℕ} (U : Field (doubleIndex n)) (g : Site 4 n → SU2) : Site 4 (doubleIndex n) → SU2:=
  fun x=>(coordinateGauge U x)⁻¹*g (lowerSite x)

@[simp] lemma extendFrame_double {n : ℕ} (U : Field (doubleIndex n)) (g : Site 4 n → SU2) (x : Site 4 n) :
    extendFrame U g (doubleSite x)=g x := by
  simp only [extendFrame,coordinateGauge_doubleSite,lowerSite_doubleSite,inv_one,one_mul]

/-- Flat fine targets need only have the prescribed actual ordered coarse product. -/
theorem extendFrame_referenceLift {n : ℕ} (P : Field n) (U : Field (doubleIndex n))
    (hU : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U=0)
    (g : Site 4 n → SU2) (hg : WilsonDyadicGeometry.gaugeAct g P=blockField U) :
    WilsonDyadicGeometry.gaugeAct (extendFrame U g) (referenceLift P)=U := by
  have hzero:=SU2WilsonAveragedEntropy.zero_action_gaugeFix U hU
  change WilsonDyadicGeometry.gaugeAct ((coordinateGauge U)⁻¹*(fun x=>g (lowerSite x))) (referenceLift P)=U
  rw [gaugeAct_comp,←referenceLift_gaugeAct,hg,←hzero,gaugeFix,gaugeAct_inv_cancel]

/-- The adjoint action on the three real logarithmic directions. -/
def adjointLinear (g : SU2) : Vector →ₗ[ℝ] Vector:=
  vectorL.comp ((frame g g).toLinearEquiv.toLinearMap.comp imaginary)

lemma imaginary_adjointLinear (g : SU2) (a : Vector) :
    imaginary (adjointLinear g a)=frame g g (imaginary a) := by
  have hg : frame g g (1:ℍ)=1:=by
    rw [←quaternion_one,frame_quaternion]
    simp only [mul_one,mul_inv_cancel,quaternion_one]
  have hre : (frame g g (imaginary a)).re=0:=by
    have h:=(frame g g).inner_map_map (1:ℍ) (imaginary a)
    simpa only [hg,SU2WilsonAveragedHessian.inner_one,imaginary_re] using h
  change imaginary (vectorL (frame g g (imaginary a)))=_
  rw [imaginary_vectorL]
  apply Quaternion.ext
  · exact hre.symm
  · rfl
  · rfl
  · rfl

lemma norm_adjointLinear (g : SU2) (a : Vector) : ‖adjointLinear g a‖=‖a‖ := by
  rw [←norm_imaginary,imaginary_adjointLinear,(frame g g).norm_map,norm_imaginary]

def adjointIsometry (g : SU2) : Vector →ₗᵢ[ℝ] Vector where
  toLinearMap:=adjointLinear g
  norm_map':=norm_adjointLinear g

def adjointEquiv (g : SU2) : Vector ≃ₗᵢ[ℝ] Vector:=
  LinearIsometryEquiv.ofSurjective (adjointIsometry g)
    (LinearMap.surjective_of_injective (adjointIsometry g).injective)

lemma imaginary_adjointEquiv (g : SU2) (a : Vector) :
    imaginary (adjointEquiv g a)=frame g g (imaginary a) := by
  exact imaginary_adjointLinear g a

lemma expChart_adjointEquiv (g : SU2) (a : Vector) :
    expChart (adjointEquiv g a)=g*expChart a*g⁻¹ := by
  apply quaternion_injective
  simp only [quaternion_expChart,imaginary_adjointEquiv,frame_apply,quaternion_mul,quaternion_inv]
  letI : NormedAlgebra ℚ ℍ:=NormedAlgebra.restrictScalars ℚ ℝ ℍ
  exact NormedSpace.exp_conj _ _ (norm_ne_zero_iff.mp (by rw [norm_quaternion]; norm_num))

/-- Each three-dimensional rotation preserves its Lebesgue measure, then so does their true product. -/
theorem integral_adjointPi {ι : Type*} [Fintype ι] (g : ι → SU2) (F : (ι → Vector) → ℝ) :
    (∫A : ι → Vector,F (fun i=>adjointEquiv (g i) (A i)))=∫A : ι → Vector,F A := by
  let e:=MeasurableEquiv.piCongrRight (fun i=>(adjointEquiv (g i)).toMeasurableEquiv)
  have hm : MeasurePreserving e volume volume:=
    measurePreserving_pi (fun _ : ι=>(volume : Measure Vector)) (fun _=>volume)
      (fun i=>(adjointEquiv (g i)).measurePreserving)
  exact hm.integral_comp' F


/-- Fixed gauge frames for any compatible flat target family. -/
def matchingFrames (n : ℕ) (B : ∀j,Field (scaleIndex n j)) :
    (j : ℕ) → (Site 4 (scaleIndex n j) → SU2)
  | 0=>1
  | j+1=>extendFrame (B (j+1)) (matchingFrames n B j)

lemma matchingFrames_double (n : ℕ) (B : ∀j,Field (scaleIndex n j)) (j : ℕ) (x : Site 4 (scaleIndex n j)) :
    matchingFrames n B (j+1) (doubleSite x)=matchingFrames n B j x := by
  exact extendFrame_double _ _ x

/-- All global flat holonomies are retained; no trivial-holonomy gauge is required. -/
theorem matchingFrames_reference (n : ℕ) (B : ∀j,Field (scaleIndex n j))
    (hflat : ∀j,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n j) (B j)=0)
    (hblock : ∀j,blockField (B (j+1))=B j) :
    ∀j,WilsonDyadicGeometry.gaugeAct (matchingFrames n B j) (referenceFamily n (B 0) j)=B j := by
  intro j
  induction j with
  | zero=>
    funext l
    simp only [matchingFrames,referenceFamily,WilsonDyadicGeometry.gaugeAct,Pi.one_apply,one_mul,inv_one,mul_one]
  | succ j ih=>
    exact extendFrame_referenceLift (referenceFamily n (B 0) j) (B (j+1)) (hflat (j+1))
      (matchingFrames n B j) (by rw [ih,hblock])

open SU2WilsonAveragedFlat (cartan quaternion_cartan)

def cartanFamily (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hu : ∀j μ,‖u j μ‖=1) :
    ∀j,Field (scaleIndex n j):=fun j l=>cartan (u j l.2) (hu j l.2)

lemma cartanFamily_flat (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hu : ∀j μ,‖u j μ‖=1) (j : ℕ) :
    SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n j) (cartanFamily n u hu j)=0 := by
  have hp (p : Plaquette 4 (scaleIndex n j)) : holonomy (fun i=>cartanFamily n u hu j (linkAt p i))=1:=
    SU2WilsonAveragedFlat.holonomy_background (u j) (hu j) _ (fun l=>quaternion_cartan _ _) p
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  simp only [hp,SU2WilsonAssembly.Periodic.potential_one,sum_const_zero]

lemma cartanFamily_block (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hu : ∀j μ,‖u j μ‖=1)
    (hu2 : ∀j μ,(u (j+1) μ)^2=u j μ) (j : ℕ) :
    blockField (cartanFamily n u hu (j+1))=cartanFamily n u hu j := by
  funext l
  apply quaternion_injective
  change quaternion (cartan (u (j+1) l.2) (hu (j+1) l.2)*cartan (u (j+1) l.2) (hu (j+1) l.2))=
    quaternion (cartan (u j l.2) (hu j l.2))
  rw [quaternion_mul,quaternion_cartan,quaternion_cartan,←Quaternion.coeComplex_mul]
  exact congrArg (fun z : ℂ=>(z:ℍ)) (by simpa only [pow_two] using hu2 j l.2)

/-- The actual canonical flat history is gauge equivalent to its constant Cartan representative at every scale. -/
theorem matchingFrames_cartan (n : ℕ) (u : ℕ → Fin 4 → ℂ) (hu : ∀j μ,‖u j μ‖=1)
    (hu2 : ∀j μ,(u (j+1) μ)^2=u j μ) (j : ℕ) :
    WilsonDyadicGeometry.gaugeAct (matchingFrames n (cartanFamily n u hu) j)
      (referenceFamily n (cartanFamily n u hu 0) j)=cartanFamily n u hu j :=
  matchingFrames_reference n _ (cartanFamily_flat n u hu) (cartanFamily_block n u hu hu2) j


/-- Explicit nonvacuous compatible Cartan roots for any real link angles. -/
def cartanRoots (θ : Fin 4 → ℝ) (j : ℕ) (μ : Fin 4) : ℂ:=
  Complex.exp (Complex.I*(θ μ/(2:ℝ)^j:ℝ))

lemma norm_cartanRoots (θ : Fin 4 → ℝ) (j : ℕ) (μ : Fin 4) : ‖cartanRoots θ j μ‖=1 := by
  unfold cartanRoots
  rw [Complex.norm_exp]
  have he : (Complex.I*((θ μ/(2:ℝ)^j:ℝ):ℂ)).re=0:=by
    simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_self]
  rw [he,Real.exp_zero]

lemma cartanRoots_square (θ : Fin 4 → ℝ) (j : ℕ) (μ : Fin 4) :
    (cartanRoots θ (j+1) μ)^2=cartanRoots θ j μ := by
  have he : θ μ/(2:ℝ)^(j+1)+θ μ/(2:ℝ)^(j+1)=θ μ/(2:ℝ)^j:=by
    rw [pow_succ]
    field_simp
    ring
  simp only [cartanRoots,pow_two,←Complex.exp_add,←mul_add,←Complex.ofReal_add,he]

/-- All compatible fine/coarse gauges preserve the complete soft penalty, even at zero centers. -/
lemma softPenalty_gauge {n : ℕ} (g : Site 4 (doubleIndex n) → SU2) (V : Field n) (U : Field (doubleIndex n)) :
    softPenalty (WilsonDyadicGeometry.gaugeAct (fun x=>g (doubleSite x)) V)
      (WilsonDyadicGeometry.gaugeAct g U)=softPenalty V U := by
  unfold softPenalty
  apply sum_congr rfl
  intro l _
  have he : mean (WilsonDyadicGeometry.gaugeAct g U) l=
      frame (g (doubleSite l.1)) (g (doubleSite (l.1+step l.2))) (mean U l):=by
    simp only [mean_gauge,frame_apply,quaternion_inv]
  change ‖mean (WilsonDyadicGeometry.gaugeAct g U) l‖-
    pairing (g (doubleSite l.1)*V l*(g (doubleSite (l.1+step l.2)))⁻¹)
      (mean (WilsonDyadicGeometry.gaugeAct g U) l)=_
  rw [he,(frame _ _).norm_map,pairing_frame]

lemma softPenalty_gauge_compatible {n : ℕ} (g : Site 4 n → SU2)
    (h : Site 4 (doubleIndex n) → SU2) (hh : ∀x,h (doubleSite x)=g x)
    (V : Field n) (U : Field (doubleIndex n)) :
    softPenalty (WilsonDyadicGeometry.gaugeAct g V) (WilsonDyadicGeometry.gaugeAct h U)=softPenalty V U := by
  have he : (fun x=>h (doubleSite x))=g:=funext hh
  rw [←he]
  exact softPenalty_gauge h V U

lemma density_gauge_compatible {n : ℕ} (s : ℝ) (g : Site 4 n → SU2)
    (h : Site 4 (doubleIndex n) → SU2) (hh : ∀x,h (doubleSite x)=g x)
    (V : Field n) (U : Field (doubleIndex n)) :
    density n s (WilsonDyadicGeometry.gaugeAct g V,WilsonDyadicGeometry.gaugeAct h U)=density n s (V,U) := by
  have he : (fun x=>h (doubleSite x))=g:=funext hh
  rw [←he]
  exact density_gauge n s h U V

def historyGaugeAct (n : ℕ) (G : ∀j,Site 4 (scaleIndex n j) → SU2) : (j : ℕ) → History n j → History n j
  | 0,U=>WilsonDyadicGeometry.gaugeAct (G 1) U
  | j+1,h=>(WilsonDyadicGeometry.gaugeAct (G (j+2)) h.1,historyGaugeAct n G j h.2)

lemma finest_historyGaugeAct (n : ℕ) (G : ∀j,Site 4 (scaleIndex n j) → SU2) (j : ℕ) (h : History n j) :
    finestField n j (historyGaugeAct n G j h)=WilsonDyadicGeometry.gaugeAct (G (j+1)) (finestField n j h) := by
  cases j <;> rfl

lemma historyPenalty_gauge (n : ℕ) (G : ∀j,Site 4 (scaleIndex n j) → SU2)
    (hG : ∀j x,G (j+1) (doubleSite x)=G j x) : ∀j (V : Field n) (h : History n j),
    historyPenalty n j (WilsonDyadicGeometry.gaugeAct (G 0) V,historyGaugeAct n G j h)=historyPenalty n j (V,h) := by
  intro j
  induction j with
  | zero=>intro V h;exact softPenalty_gauge_compatible (G 0) (G 1) (hG 0) V h
  | succ j ih=>
    intro V h
    change softPenalty (finestField n j (historyGaugeAct n G j h.2)) (WilsonDyadicGeometry.gaugeAct (G (j+2)) h.1)+
      historyPenalty n j (WilsonDyadicGeometry.gaugeAct (G 0) V,historyGaugeAct n G j h.2)=_
    rw [finest_historyGaugeAct,softPenalty_gauge_compatible (G (j+1)) (G (j+2)) (hG (j+1)),ih]
    rfl

lemma historyKernel_gauge (n : ℕ) (G : ∀j,Site 4 (scaleIndex n j) → SU2)
    (hG : ∀j x,G (j+1) (doubleSite x)=G j x) (s : ℝ) : ∀j (V : Field n) (h : History n j),
    historyKernel n s j (WilsonDyadicGeometry.gaugeAct (G 0) V,historyGaugeAct n G j h)=historyKernel n s j (V,h) := by
  intro j
  induction j with
  | zero=>intro V h;exact density_gauge_compatible s (G 0) (G 1) (hG 0) V h
  | succ j ih=>
    intro V h
    change density (scaleIndex n (j+1)) s (finestField n j (historyGaugeAct n G j h.2),
      WilsonDyadicGeometry.gaugeAct (G (j+2)) h.1)*
      historyKernel n s j (WilsonDyadicGeometry.gaugeAct (G 0) V,historyGaugeAct n G j h.2)=_
    rw [finest_historyGaugeAct,density_gauge_compatible s (G (j+1)) (G (j+2)) (hG (j+1)),ih]
    rfl

/-- Exact invariance of the entire classical history; all intermediate mismatches are retained. -/
theorem historyAction_gauge (n j : ℕ) (G : ∀k,Site 4 (scaleIndex n k) → SU2)
    (hG : ∀k x,G (k+1) (doubleSite x)=G k x) (α : ℝ) (V : Field n) (h : History n j) :
    historyAction n j α (WilsonDyadicGeometry.gaugeAct (G 0) V,historyGaugeAct n G j h)=historyAction n j α (V,h) := by
  simp only [historyAction,ContinuousMap.coe_mk,finest_historyGaugeAct,
    SU2WilsonAssembly.ScaleTwo.totalAction_gauge,historyPenalty_gauge n G hG]

/-- Every finite-parameter normalizer is preserved, without a small-field or center-length premise. -/
theorem historyCost_gauge (n j : ℕ) (G : ∀k,Site 4 (scaleIndex n k) → SU2)
    (hG : ∀k x,G (k+1) (doubleSite x)=G k x) (β α : ℝ) (V : Field n) (h : History n j) :
    historyCost n j β α (WilsonDyadicGeometry.gaugeAct (G 0) V,historyGaugeAct n G j h)=historyCost n j β α (V,h) := by
  simp only [historyCost,ContinuousMap.coe_mk,finest_historyGaugeAct,
    SU2WilsonAssembly.ScaleTwo.totalAction_gauge,historyKernel_gauge n G hG]


/-- Exactly the four second halves and forty-five co-tree links in each cell are free. -/
def freeEdge (n : ℕ) : RootIndex n → Link 4 (doubleIndex n)
  | .inl l=>blockEdge l 1
  | .inr i=>i.val.val

/-- A group perturbation on each actual free link, and the identity on every tree link. -/
def extendNoise (n : ℕ) (u : RootConfig n) (e : Link 4 (doubleIndex n)) : SU2:=
  match (blockIndexEquiv 4 n).symm e with
  | .inl (.inl _)=>1
  | .inl (.inr l)=>u (.inl l)
  | .inr j=>if h : IsTree j.val then 1 else u (.inr ⟨j,h⟩)

lemma extendNoise_index (n : ℕ) (u : RootConfig n)
    (s : (Link 4 n ⊕ Link 4 n) ⊕ UnusedLink 4 n) :
    extendNoise n u ((blockIndexEquiv 4 n) s)=
      match s with
      | .inl (.inl _)=>1
      | .inl (.inr l)=>u (.inl l)
      | .inr j=>if h : IsTree j.val then 1 else u (.inr ⟨j,h⟩) := by
  unfold extendNoise
  rw [Equiv.symm_apply_apply]

lemma rootedSection_eq_extendNoise (n : ℕ) (R : Field n) (u : RootConfig n) :
    rootedSection n R u=extendNoise n u*referenceLift R := by
  funext e
  change rootedSection n R u e=extendNoise n u e*referenceLift R e
  obtain ⟨s,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  rcases s with (l|l)|j
  · rw [extendNoise_index]
    dsimp only
    simp only [Pi.mul_apply,one_mul]
    simp only [rootedSection,blockIndexEquiv_first,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_first,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply,
      referenceLift_tree R _ (isTree_first l)]
  · have hr:=congrFun (blockField_referenceLift R) l
    change referenceLift R (blockEdge l 0)*referenceLift R (blockEdge l 1)=R l at hr
    rw [referenceLift_tree R _ (isTree_first l),one_mul] at hr
    rw [extendNoise_index]
    dsimp only
    simp only [rootedSection,blockIndexEquiv_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply,inv_one,one_mul,Pi.mul_apply,hr]
  · rw [extendNoise_index]
    dsimp only
    simp only [Pi.mul_apply,blockIndexEquiv_unused,
      rootedSection,SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_unused]
    by_cases hj : IsTree j.val
    · rw [dif_pos hj,SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_tree n (1,1) _ j hj,
        referenceLift_tree R _ hj]
      simp only [Prod.snd,Pi.one_apply,one_mul]
    · rw [dif_neg hj,SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_cotree n (1,1) _ j hj]
      rfl

lemma extendNoise_map (n : ℕ) (f : Link 4 (doubleIndex n) → SU2 → SU2)
    (hf : ∀e,f e 1=1) (u : RootConfig n) (e : Link 4 (doubleIndex n)) :
    extendNoise n (fun i=>f (freeEdge n i) (u i)) e=f e (extendNoise n u e) := by
  obtain ⟨s,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  rcases s with (l|l)|j
  · rw [extendNoise_index,extendNoise_index]
    exact (hf _).symm
  · rw [extendNoise_index,extendNoise_index]
    rfl
  · rw [extendNoise_index,extendNoise_index]
    dsimp only
    split_ifs <;> simp only [hf,freeEdge,blockIndexEquiv_unused]

def conjugateRootNoise (n : ℕ) (g : Site 4 (doubleIndex n) → SU2) (u : RootConfig n) : RootConfig n:=
  fun i=>(g (freeEdge n i).1)⁻¹*u i*g (freeEdge n i).1

/-- Exact group identity, with arbitrary free group perturbations rather than a tangent approximation. -/
theorem gauge_rootedSection_conjugate (n : ℕ) (g : Site 4 (doubleIndex n) → SU2) (R : Field n) (u : RootConfig n) :
    WilsonDyadicGeometry.gaugeAct g (rootedSection n R (conjugateRootNoise n g u))=
      extendNoise n u*WilsonDyadicGeometry.gaugeAct g (referenceLift R) := by
  rw [rootedSection_eq_extendNoise]
  funext e
  have he:=extendNoise_map n (fun e v=>(g e.1)⁻¹*v*g e.1) (fun e=>by group) u e
  change g e.1*(extendNoise n (conjugateRootNoise n g u) e*referenceLift R e)*
      (g (e.1+step e.2))⁻¹=extendNoise n u e*(g e.1*referenceLift R e*(g (e.1+step e.2))⁻¹)
  rw [show extendNoise n (conjugateRootNoise n g u) e=(g e.1)⁻¹*extendNoise n u e*g e.1 from he]
  group

/-- Product Haar measure is preserved by arbitrary fixed component conjugations. -/
theorem integral_conjugatePi {ι : Type*} [Fintype ι] (g : ι → SU2) (F : (ι → SU2) → ℝ) :
    (∫u : ι → SU2,F (fun i=>(g i)⁻¹*u i*g i))=∫u : ι → SU2,F u := by
  let e:=MeasurableEquiv.piCongrRight (fun i=>
    (MeasurableEquiv.mulLeft ((g i)⁻¹)).trans (MeasurableEquiv.mulRight (g i)))
  have hm : MeasurePreserving e volume volume:=
    measurePreserving_pi (fun _ : ι=>(volume : Measure SU2)) (fun _=>volume)
      (fun i=>(measurePreserving_mul_right volume (g i)).comp
        (measurePreserving_mul_left volume ((g i)⁻¹)))
  exact hm.integral_comp' F

def noiseFrames (n : ℕ) (G : ∀k,Site 4 (scaleIndex n k) → SU2) :
    (j : ℕ) → NoiseIndex n j → SU2
  | 0,i=>G 1 (freeEdge n i).1
  | j+1,.inl i=>noiseFrames n G j i
  | j+1,.inr i=>G (j+2) (freeEdge (scaleIndex n (j+1)) i).1

def conjugateNoises (n : ℕ) (G : ∀k,Site 4 (scaleIndex n k) → SU2) (j : ℕ)
    (u : NoiseConfig n j) : NoiseConfig n j:=
  fun i=>(noiseFrames n G j i)⁻¹*u i*noiseFrames n G j i

/-- Every field has its own actual free group variables about the supplied background. -/
def freeHistory (n : ℕ) (B : ∀k,Field (scaleIndex n k)) :
    (j : ℕ) → NoiseConfig n j → History n j
  | 0,u=>fun e=>extendNoise n u e*B 1 e
  | j+1,u=>((fun e=>extendNoise (scaleIndex n (j+1)) (fun i=>u (.inr i)) e*B (j+2) e),
      freeHistory n B j (fun i=>u (.inl i)))

/-- An exact nonlinear chart identity at all levels, not only an equality of quadratic forms. -/
theorem gauge_fixedRootMap_conjugate (n : ℕ) (B : ∀k,Field (scaleIndex n k))
    (G : ∀k,Site 4 (scaleIndex n k) → SU2)
    (hframe : ∀k,WilsonDyadicGeometry.gaugeAct (G k) (referenceFamily n (B 0) k)=B k) :
    ∀j (u : NoiseConfig n j),
      historyGaugeAct n G j (fixedRootMap n j (B 0) (conjugateNoises n G j u))=freeHistory n B j u := by
  intro j
  induction j with
  | zero=>
    intro u
    change WilsonDyadicGeometry.gaugeAct (G 1) (rootedSection n (B 0) (conjugateRootNoise n (G 1) u))=_
    erw [gauge_rootedSection_conjugate]
    have hf := hframe 1
    simp only [referenceFamily] at hf
    rw [freeHistory]
    funext e
    exact congrArg (extendNoise n u e * ·) (congrFun hf e)
  | succ j ih=>
    intro u
    change (WilsonDyadicGeometry.gaugeAct (G (j+2))
      (rootedSection (scaleIndex n (j+1)) (referenceFamily n (B 0) (j+1))
        (conjugateRootNoise (scaleIndex n (j+1)) (G (j+2)) (fun i=>u (.inr i)))),
      historyGaugeAct n G j (fixedRootMap n j (B 0) (conjugateNoises n G j (fun i=>u (.inl i)))))=_
    erw [gauge_rootedSection_conjugate,ih]
    have hf := hframe (j+2)
    rw [referenceFamily] at hf
    rw [freeHistory]
    apply Prod.ext
    · funext e
      exact congrArg (extendNoise (scaleIndex n (j+1)) (fun i=>u (.inr i)) e * ·) (congrFun hf e)
    · rfl

lemma gaugeAct_one {n : ℕ} (U : Field n) : WilsonDyadicGeometry.gaugeAct (1 : Site 4 n → SU2) U=U := by
  funext l
  simp only [WilsonDyadicGeometry.gaugeAct,Pi.one_apply,one_mul,inv_one,mul_one]

/-- All actual normalizers survive the free-coordinate change exactly. -/
theorem freeCost_eq_fixedCost (n j : ℕ) (B : ∀k,Field (scaleIndex n k))
    (G : ∀k,Site 4 (scaleIndex n k) → SU2)
    (hG : ∀k x,G (k+1) (doubleSite x)=G k x) (hG0 : G 0=1)
    (hframe : ∀k,WilsonDyadicGeometry.gaugeAct (G k) (referenceFamily n (B 0) k)=B k)
    (β α : ℝ) (u : NoiseConfig n j) :
    historyCost n j β α (B 0,freeHistory n B j u)=fixedCost n j β α (B 0) (conjugateNoises n G j u) := by
  have hc:=historyCost_gauge n j G hG β α (B 0) (fixedRootMap n j (B 0) (conjugateNoises n G j u))
  rw [gauge_fixedRootMap_conjugate n B G hframe,hG0,gaugeAct_one] at hc
  exact hc

/-- The implementing relative Haar density in independent background link coordinates. -/
theorem relativeDensity_eq_freeIntegral (n j : ℕ) (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (β α : ℝ) :
    relativeDensity n j β α (B 0)=
      ∫u : NoiseConfig n j,Real.exp (-historyCost n j β α (B 0,freeHistory n B j u)) := by
  rw [relativeDensity_eq_fixedIntegral]
  have hc (u : NoiseConfig n j):=freeCost_eq_fixedCost n j B (matchingFrames n B)
    (matchingFrames_double n B) rfl (matchingFrames_reference n B hflat hblock) β α u
  simp_rw [hc]
  exact (integral_conjugatePi (noiseFrames n (matchingFrames n B) j) (fixedWeight n j β α (B 0))).symm

/-- The fixed frame rotation on every genuine logarithmic free-link variable. -/
def rotateTangent (n : ℕ) (G : ∀k,Site 4 (scaleIndex n k) → SU2) (j : ℕ)
    (A : HistoryTangent n j) : HistoryTangent n j:=
  fun i=>adjointEquiv ((noiseFrames n G j i)⁻¹) (A i)

lemma conjugateNoises_exp (n : ℕ) (G : ∀k,Site 4 (scaleIndex n k) → SU2)
    (j : ℕ) (A : HistoryTangent n j) (t : ℝ) :
    conjugateNoises n G j (fun i=>expChart (t • A i))=
      fun i=>expChart (t • rotateTangent n G j A i) := by
  funext i
  have he:=expChart_adjointEquiv ((noiseFrames n G j i)⁻¹) (t • A i)
  simpa only [conjugateNoises,rotateTangent,map_smul,inv_inv] using he.symm

/-- The raw-background tangent is the actual joint Hessian under a proved rotation. -/
def freeTangentAction (n j : ℕ) (α : ℝ) (B : ∀k,Field (scaleIndex n k))
    (A : HistoryTangent n j) : ℝ:=
  fixedTangentAction n j α (B 0) (rotateTangent n (matchingFrames n B) j A)

/-- Pointwise limit of the full normalized implementing cost in the raw free-link chart. -/
theorem tendsto_freeCost_tangent {α : ℝ} (hα : 0<α) (n j : ℕ)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (A : HistoryTangent n j) :
    Tendsto (fun t : ℝ=>historyCost n j ((t^2)⁻¹) α
      (B 0,freeHistory n B j (fun i=>expChart (t • A i)))) (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (freeTangentAction n j α B A)) := by
  have hc (t : ℝ):=freeCost_eq_fixedCost n j B (matchingFrames n B)
    (matchingFrames_double n B) rfl (matchingFrames_reference n B hflat hblock)
    ((t^2)⁻¹) α (fun i=>expChart (t • A i))
  simp_rw [conjugateNoises_exp] at hc
  simpa only [hc,freeTangentAction] using
    tendsto_fixedCost_tangent hα n j (B 0) (hflat 0) (rotateTangent n (matchingFrames n B) j A)

/-- No determinant or Jacobian is supplied: the genuine product Lebesgue measure is preserved. -/
theorem freeTangentPartition_eq {α : ℝ} (hα : 0<α) (n j : ℕ)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction n (B 0)=0) :
    (∫A : HistoryTangent n j,Real.exp (-freeTangentAction n j α B A))=
      historyTangentPartition n j α (B 0) := by
  rw [←fixedTangentPartition_eq hα n j (B 0) hflat]
  exact integral_adjointPi (fun i=>(noiseFrames n (matchingFrames n B) j i)⁻¹)
    (fun A=>Real.exp (-fixedTangentAction n j α (B 0) A))

/-- The same exact coordinate identity for the classical action. -/
theorem freeAction_eq_fixedAction (n j : ℕ) (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (α : ℝ) (u : NoiseConfig n j) :
    historyAction n j α (B 0,freeHistory n B j u)=
      historyAction n j α (B 0,fixedRootMap n j (B 0) (conjugateNoises n (matchingFrames n B) j u)) := by
  have hc:=historyAction_gauge n j (matchingFrames n B) (matchingFrames_double n B) α
    (B 0) (fixedRootMap n j (B 0) (conjugateNoises n (matchingFrames n B) j u))
  rw [gauge_fixedRootMap_conjugate n B _ (matchingFrames_reference n B hflat hblock),
    show matchingFrames n B 0=1 from rfl,gaugeAct_one] at hc
  exact hc

def freeRay (n j : ℕ) (B : ∀k,Field (scaleIndex n k)) (A : HistoryTangent n j) (t : ℝ) : History n j:=
  freeHistory n B j (fun i=>expChart (t • A i))

/-- The raw chart quadratic coefficient is half its genuine ordered second derivative. -/
theorem freeTangentAction_eq_deriv2 (n j : ℕ) (α : ℝ) (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) (A : HistoryTangent n j) :
    freeTangentAction n j α B A=
      deriv (deriv (fun t : ℝ=>historyAction n j α (B 0,freeRay n j B A t))) 0/2 := by
  have he : (fun t : ℝ=>historyAction n j α (B 0,freeRay n j B A t))=
      fun t : ℝ=>fixedChartAction n j α (B 0) (t • rotateTangent n (matchingFrames n B) j A) := by
    funext t
    rw [freeRay,freeAction_eq_fixedAction n j B hflat hblock α,conjugateNoises_exp]
    rfl
  rw [he]
  rfl

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHaarFrames
