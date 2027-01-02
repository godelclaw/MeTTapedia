import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedEntropy
import Mettapedia.QuantumTheory.YangMills.SU2HaarLaplace
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Independent rooted Haar variables for the averaged Wilson kernel

The full-cell average and every original normalizer are retained. The
within-cell tree variables are removed by the existing exact Haar gauge
reduction. The auxiliary ordered products and all co-tree variables remain
independent Haar coordinates, translated relative to the supplied field.

For every positive alpha, before volume and all flat retained fields,
including nontrivial flat holonomies, the actual classical soft action is
bounded below by `D_root/(65536+32/alpha)` and above by
`(512+alpha/4) D_root`. The rooted distance is exactly the sum of Wilson
potentials of the independent translated Haar coordinates. The actual
finite-parameter relative density is their unchanged normalized-kernel
integral and has a global exponential majorant in this distance.

The local chart regularity and the vanishing normalizer correction give
the actual one-step Haar prefactor at every fixed volume and flat
background. Its tangent is half the genuine Hessian on repeated vectors,
with bounds `2 mass/(pi^2 (65536+32/alpha))` and
`(256+alpha/8) mass`, before volume and flat holonomy. The positive tangent
integral therefore gives the exact flat generated-free-energy limit as
the negative logarithm of its ratio to the identity tangent integral.

Eventual nonnegative flat free energy requires that tangent-integral ratio
to be at most one. This sign is not assumed or proved here. No Gaussian
matrix diagnostic is identified with this Hessian integral, and no
convergence rate uniform in volume or depth is asserted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion InnerProductSpace Topology ContDiff
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRooted
open SU2WilsonAveragedEntropy
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration WilsonActionTaylor
open SU2WilsonAveragedPaths SU2WilsonAveragedClassical SU2WilsonAveragedCurvature SU2WilsonAveragedKernel
open SU2WilsonAveragedBlock SU2WilsonAveragedLaplace SU2WilsonAveragedNormalizer

lemma mean_referenceLift {n : ℕ} (V : Field n) (l : Link 4 n) :
    mean (referenceLift V) l=quaternion (V l) := by
  have hp (ε : MaxwellAveragedBlock.Cell 4) : path (referenceLift V) l ε=V l := by
    rw [path_eq_gaugeFix_pair,gaugeFix_referenceLift,referenceLift_pair]
  unfold mean
  simp only [hp,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin]
  rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num

lemma softPenalty_referenceLift {n : ℕ} (V : Field n) : softPenalty V (referenceLift V)=0 := by
  unfold softPenalty
  simp only [mean_referenceLift,norm_quaternion,pairing_quaternion,mul_inv_cancel,
    SU2WilsonAssembly.Periodic.potential_one,sub_self,sub_zero,sum_const_zero]

lemma classicalAction_referenceLift {n : ℕ} (V : Field n) (α : ℝ) :
    classicalAction α V (referenceLift V)=4*SU2WilsonAssembly.ScaleTwo.totalAction n V := by
  simp only [classicalAction,SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift,softPenalty_referenceLift,mul_zero,add_zero]


lemma sum_cells_pair (n : ℕ) (f : Link 4 (doubleIndex n) → ℝ) :
    (∑ l : Link 4 n,∑ ε : MaxwellAveragedBlock.Cell 4,
      (f (MaxwellAveragedBlock.cellPoint l.1 ε,l.2)+f (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2)))=
        2*∑e,f e := by
  have hfirst : (∑ l : Link 4 n,∑ ε : MaxwellAveragedBlock.Cell 4,
      f (MaxwellAveragedBlock.cellPoint l.1 ε,l.2))=∑e,f e := by
    simp only [Fintype.sum_prod_type]
    rw [sum_comm,sum_comm (s:=univ) (t:=(univ : Finset (Fin 4)))]
    apply sum_congr rfl
    intro μ _
    exact MaxwellAveragedBlock.sum_cells (fun z=>f (z,μ))
  have hsecond : (∑ l : Link 4 n,∑ ε : MaxwellAveragedBlock.Cell 4,
      f (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2))=∑e,f e := by
    simp only [Fintype.sum_prod_type]
    rw [sum_comm,sum_comm (s:=univ) (t:=(univ : Finset (Fin 4)))]
    apply sum_congr rfl
    intro μ _
    exact MaxwellAveragedBlock.sum_cells_shift (fun z=>f (z,μ)) (step μ)
  simp only [sum_add_distrib]
  rw [hfirst,hsecond]
  ring

lemma softPenalty_le_rootedDistance {n : ℕ} (V : Field n) (U : Field (doubleIndex n)) :
    softPenalty V U≤rootedDistance V U/4 := by
  let f (e : Link 4 (doubleIndex n)):=potential (gaugeFix U e*(referenceLift V e)⁻¹)
  have hp (l : Link 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
      potential (path U l ε*(V l)⁻¹)≤2*(f (MaxwellAveragedBlock.cellPoint l.1 ε,l.2)+
        f (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2)) := by
    rw [path_eq_gaugeFix_pair,←referenceLift_pair V l.1 ε l.2]
    exact potential_product_pair_le _ _ _ _
  have hg (l : Link 4 n) :
      softGap V U l≤(1/16:ℝ)*∑ε : MaxwellAveragedBlock.Cell 4,potential (path U l ε*(V l)⁻¹) := by
    unfold softGap
    have hm:=norm_mean_le U l
    have he : pairing (V l) (mean U l)=
        (1/16:ℝ)*∑ε : MaxwellAveragedBlock.Cell 4,(1-potential (path U l ε*(V l)⁻¹)) := by
      simp only [mean,pairing,inner_smul_right,inner_sum]
      change (1/16:ℝ)*(∑ε : MaxwellAveragedBlock.Cell 4,pairing (V l) (quaternion (path U l ε)))=_
      simp only [pairing_quaternion]
    rw [he]
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat]
    linarith only [hm]
  have hs:=sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>hg l)
  have hpath:=sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>
    sum_le_sum (fun ε (_ : ε∈(univ : Finset (MaxwellAveragedBlock.Cell 4)))=>hp l ε))
  simp only [←mul_sum] at hs hpath
  rw [sum_cells_pair] at hpath
  change _≤_ at hs
  change _≤2*(2*rootedDistance V U) at hpath
  change (∑ l : Link 4 n,softGap V U l)≤rootedDistance V U/4
  nlinarith only [hs,hpath]

lemma action_le_rootedDistance {n : ℕ} (V : Field n) (U : Field (doubleIndex n)) :
    SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤
      512*rootedDistance V U+8*SU2WilsonAssembly.ScaleTwo.totalAction n V := by
  let W:=gaugeFix U
  let R:=referenceLift V
  have hp:=pair_curvatureEnergy_le_linkEnergy length length_conjugate W R
  simp only [length_sq_potential,←mul_sum] at hp
  have hd : (∑p : Plaquette 4 (doubleIndex n),potential
      (holonomy (fun i=>W (linkAt p i))*(holonomy (fun i=>R (linkAt p i)))⁻¹))≤
        256*rootedDistance V U := by
    dsimp only [W,R] at hp ⊢
    unfold rootedDistance
    linarith only [hp]
  have hsum : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) W≤
      2*(∑p : Plaquette 4 (doubleIndex n),potential
        (holonomy (fun i=>W (linkAt p i))*(holonomy (fun i=>R (linkAt p i)))⁻¹))+
          2*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) R := by
    simp only [SU2WilsonAssembly.ScaleTwo.totalAction_apply,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro p _
    let a:=holonomy (fun i=>W (linkAt p i))
    let b:=holonomy (fun i=>R (linkAt p i))
    have h:=seminorm_mul_sq_le length (a*b⁻¹) b
    rw [inv_mul_cancel_right] at h
    simp only [length_sq_potential] at h
    change potential a≤2*potential (a*b⁻¹)+2*potential b
    linarith only [h]
  dsimp only [W,R] at hsum
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift] at hsum
  change SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (WilsonDyadicGeometry.gaugeAct (coordinateGauge U) U)≤_ at hsum
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_gauge] at hsum
  linarith only [hd,hsum]

/-- Both coefficients precede volume and every flat background, including nontrivial holonomies. -/
theorem flat_classicalAction_comparison {α : ℝ} (hα : 0<α) {n : ℕ}
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (U : Field (doubleIndex n)) :
    rootedDistance V U/(65536+32/α)≤classicalAction α V U ∧
      classicalAction α V U≤(512+α/4)*rootedDistance V U := by
  have hC : 0<65536+32/α:=by positivity
  refine ⟨(div_le_iff₀ hC).mpr ?_,?_⟩
  · simpa only [mul_comm] using rootedDistance_le_action hα V U
  · have hS:=action_le_rootedDistance V U
    rw [hV,mul_zero,add_zero] at hS
    have hP:=mul_le_mul_of_nonneg_left (softPenalty_le_rootedDistance V U) hα.le
    unfold classicalAction
    nlinarith only [hS,hP]


lemma sectionField_pair_difference (n : ℕ) (c d : Field n)
    (v w : SU2WilsonAssembly.ScaleTwo.TreeGauge.Field n) :
    SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n c v*
      (SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n d w)⁻¹=
        SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n (c*d⁻¹) (v*w⁻¹) := by
  funext l
  obtain ⟨s,rfl⟩:=(blockIndexEquiv 4 n).surjective l
  rcases s with (i|i)|j
  · simp only [blockIndexEquiv_first,SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,
      SU2WilsonAssembly.ScaleTwo.chart_first,SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,
      Pi.mul_apply,Pi.inv_apply,Pi.one_apply,inv_one,mul_one]
  · simp only [blockIndexEquiv_second,SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,
      SU2WilsonAssembly.ScaleTwo.chart_second,SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,
      Pi.mul_apply,Pi.inv_apply,Pi.one_apply,inv_one,one_mul]
  · simp only [blockIndexEquiv_unused,SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,
      SU2WilsonAssembly.ScaleTwo.chart_unused,Pi.mul_apply,Pi.inv_apply]
    by_cases hj : IsTree j.val
    · rw [SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_tree n (1,1) v j hj,
        SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_tree n (1,1) w j hj,
        SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_tree n (1,1) (v*w⁻¹) j hj]
      simp
    · rw [SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_cotree n (1,1) v j hj,
        SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_cotree n (1,1) w j hj,
        SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_cotree n (1,1) (v*w⁻¹) j hj]
      rfl

lemma sum_section_potential (n : ℕ) (c : Field n) (v : SU2WilsonAssembly.ScaleTwo.TreeGauge.Field n) :
    (∑ l : Link 4 (doubleIndex n),potential (SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n c v l))=
      (∑l : Link 4 n,potential (c l))+∑j : SU2WilsonAssembly.ScaleTwo.TreeGauge.CoTreeLink n,potential (v j) := by
  rw [←(blockIndexEquiv 4 n).sum_comp
    (fun l=>potential (SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n c v l))]
  simp only [Fintype.sum_sum_type,blockIndexEquiv_first,blockIndexEquiv_second,
    blockIndexEquiv_unused,SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,
    SU2WilsonAssembly.ScaleTwo.chart_first,SU2WilsonAssembly.ScaleTwo.chart_second,
    SU2WilsonAssembly.ScaleTwo.chart_unused,SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,
    Pi.one_apply,inv_one,one_mul,SU2WilsonAssembly.Periodic.potential_one,sum_const_zero,zero_add]
  rw [←Fintype.sum_subtype_add_sum_subtype (fun j : WilsonDyadicGeometry.UnusedLink 4 n=>IsTree j.val)
    (fun j=>potential ((SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin n ((1,1),v)).2 j))]
  have ht (j : SU2WilsonAssembly.ScaleTwo.TreeGauge.TreeUnusedLink n) :
      (SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin n ((1,1),v)).2 j.val=1 :=
    SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_tree n (1,1) v j.val j.property
  have hc (j : SU2WilsonAssembly.ScaleTwo.TreeGauge.CoTreeLink n) :
      (SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin n ((1,1),v)).2 j.val=v j :=
    SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_cotree n (1,1) v j.val j.property
  simp only [ht,hc,SU2WilsonAssembly.Periodic.potential_one,sum_const_zero,zero_add]

lemma rootedDistance_section (n : ℕ) (V c : Field n) (v : SU2WilsonAssembly.ScaleTwo.TreeGauge.Field n) :
    rootedDistance V (SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n c v)=
      (∑l : Link 4 n,potential (c l*(V l)⁻¹))+
        ∑j : SU2WilsonAssembly.ScaleTwo.TreeGauge.CoTreeLink n,potential
          (v j*(SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n V j)⁻¹) := by
  unfold rootedDistance
  rw [SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField,
    ←SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField_referenceField n V]
  have h:=sectionField_pair_difference n c V v (SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n V)
  change (∑e,potential ((SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n c v*
    (SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n V
      (SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n V))⁻¹) e))=_
  rw [h,sum_section_potential]
  rfl

abbrev RootIndex (n : ℕ):=Link 4 n ⊕ SU2WilsonAssembly.ScaleTwo.TreeGauge.CoTreeLink n
abbrev RootConfig (n : ℕ):=RootIndex n → SU2

/-- Relative rooted Haar coordinates; the retained map remains the full path average. -/
def rootedSection (n : ℕ) (V : Field n) (u : RootConfig n) : Field (doubleIndex n):=
  SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n
    ((fun l=>u (.inl l))*V)
    ((fun j=>u (.inr j))*SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n V)

@[fun_prop] lemma continuous_sectionPair (n : ℕ) :
    Continuous (fun p : Field n × SU2WilsonAssembly.ScaleTwo.TreeGauge.Field n=>
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n p.1 p.2) := by
  exact (WilsonBlockElimination.PairedLinks.continuous_chart (blockIndexEquiv 4 n)).comp
    (continuous_fst.prodMk ((SU2WilsonAssembly.ScaleTwo.TreeGauge.continuous_rawJoin n).comp
      (continuous_const.prodMk continuous_snd)))

@[fun_prop] lemma continuous_rootedSection (n : ℕ) (V : Field n) : Continuous (rootedSection n V) := by
  have hc : Continuous (fun u : RootConfig n=>(fun l : Link 4 n=>u (.inl l))*V):=
    (continuous_pi (fun l=>continuous_apply ((Sum.inl l) : RootIndex n))).mul continuous_const
  have hv : Continuous (fun u : RootConfig n=>(fun j : SU2WilsonAssembly.ScaleTwo.TreeGauge.CoTreeLink n=>u (.inr j))*
      SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n V):=
    (continuous_pi (fun j=>continuous_apply ((Sum.inr j) : RootIndex n))).mul continuous_const
  have h:= (continuous_sectionPair n).comp (hc.prodMk hv)
  change Continuous (fun u : RootConfig n=>
    SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n
      ((fun l : Link 4 n=>u (Sum.inl l))*V)
      ((fun j : SU2WilsonAssembly.ScaleTwo.TreeGauge.CoTreeLink n=>u (Sum.inr j))*
        SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n V)) at h
  exact h

lemma rootedSection_one (n : ℕ) (V : Field n) : rootedSection n V 1=referenceLift V := by
  unfold rootedSection
  change SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n ((1 : Field n)*V)
    ((1 : SU2WilsonAssembly.ScaleTwo.TreeGauge.Field n)*SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n V)=_
  rw [one_mul,one_mul,SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField_referenceField]

lemma rootedDistance_rootedSection (n : ℕ) (V : Field n) (u : RootConfig n) :
    rootedDistance V (rootedSection n V u)=∑i : RootIndex n,potential (u i) := by
  rw [rootedSection,rootedDistance_section]
  simp only [Pi.mul_apply,mul_inv_cancel_right,Fintype.sum_sum_type]

/-- Exact Haar reduction with every redundant tree coordinate removed and every free variable kept. -/
theorem integral_rootedSection (n : ℕ) (V : Field n) (F : C(Field (doubleIndex n),ℝ))
    (hF : ∀U,F (gaugeFix U)=F U) :
    (∫U,F U)=∫u : RootConfig n,F (rootedSection n V u) := by
  let G : C(Field n × SU2WilsonAssembly.ScaleTwo.TreeGauge.Field n,ℝ):=
    ⟨fun p=>F (SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField n p.1 p.2),
      F.continuous.comp (continuous_sectionPair n)⟩
  let e:=MeasurableEquiv.sumPiEquivProdPi (fun _ : RootIndex n=>SU2)
  let R : Field n × SU2WilsonAssembly.ScaleTwo.TreeGauge.Field n:=
    (V,SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n V)
  have hm : MeasurePreserving (fun u : RootConfig n=>e u*R) volume volume:=
    ((measurePreserving_pi (fun _ : Link 4 n=>(volume : Measure SU2)) (fun _=>volume)
        (fun l=>measurePreserving_mul_right volume (V l))).prod
      (measurePreserving_pi (fun _ : SU2WilsonAssembly.ScaleTwo.TreeGauge.CoTreeLink n=>(volume : Measure SU2))
        (fun _=>volume) (fun j=>measurePreserving_mul_right volume
          (SU2WilsonAssembly.ScaleTwo.TreeGauge.referenceField n V j)))).comp
      (volume_measurePreserving_sumPiEquivProdPi (fun _ : RootIndex n=>SU2))
  rw [SU2WilsonAveragedGauge.integral_rooted n F hF]
  change (∫c : Field n,∫v : SU2WilsonAssembly.ScaleTwo.TreeGauge.Field n,G (c,v))=_
  rw [←integral_prod _ (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume G.continuous)]
  have hi : (∫u : RootConfig n,G (e u*R))=∫p,G p := by
    rw [←hm.map_eq]
    exact (integral_map hm.measurable.aemeasurable
      (by simpa only [hm.map_eq] using G.continuous.aestronglyMeasurable)).symm
  exact hi.symm

lemma jointCost_gaugeFix {n : ℕ} (β α : ℝ) (V : Field n) (U : Field (doubleIndex n)) :
    jointCost β α V (gaugeFix U)=jointCost β α V U := by
  unfold jointCost
  rw [show SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (gaugeFix U)=
    SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U from
      SU2WilsonAssembly.ScaleTwo.totalAction_gauge _ _ _]
  simp only [SU2WilsonAveragedGauge.mean_gaugeFix]

/-- Actual normalized joint cost in the independent rooted Haar variables. -/
def rootedCost (n : ℕ) (β α : ℝ) (V : Field n) : C(RootConfig n,ℝ):=
  (historyCost n 0 β α).comp ⟨fun u=>(V,rootedSection n V u),continuous_const.prodMk (continuous_rootedSection n V)⟩

lemma rootedCost_apply (n : ℕ) (β α : ℝ) (V : Field n) (u : RootConfig n) :
    rootedCost n β α V u=jointCost β α V (rootedSection n V u) := by
  exact historyCost_zero n β α V (rootedSection n V u)

def rootedWeight (n : ℕ) (β α : ℝ) (V : Field n) : C(RootConfig n,ℝ):=
  ⟨fun u=>Real.exp (-rootedCost n β α V u),by fun_prop⟩

/-- The implementing normalized-kernel integral, with its aligned baseline retained. -/
theorem relativeDensity_eq_rootedIntegral (n : ℕ) (β α : ℝ) (V : Field n) :
    relativeDensity n 0 β α V=∫u : RootConfig n,rootedWeight n β α V u := by
  rw [←integral_exp_neg_historyCost]
  let F : C(Field (doubleIndex n),ℝ):=⟨fun U=>Real.exp (-historyCost n 0 β α (V,U)),by fun_prop⟩
  have hF : ∀U,F (gaugeFix U)=F U := by
    intro U
    have h := (historyCost_zero n β α V (gaugeFix U)).trans
      ((jointCost_gaugeFix β α V U).trans (historyCost_zero n β α V U).symm)
    exact congrArg (fun x : ℝ => Real.exp (-x)) h
  exact integral_rootedSection n V F hF

/-- A global dominating bound for the actual finite-parameter normalized kernel.
The positive coefficient precedes volume and every retained field. -/
theorem rootedWeight_potential_bound {α β : ℝ} (hα : 0<α) (hβ : 0<β)
    (n : ℕ) (V : Field n) (u : RootConfig n) :
    ‖rootedWeight n β α V u‖≤
      Real.exp (-β*(65536+32/α)⁻¹*(∑i : RootIndex n,potential (u i))) := by
  have hC : 0<65536+32/α:=by positivity
  have hd:=rootedDistance_le_action hα V (rootedSection n V u)
  rw [rootedDistance_rootedSection] at hd
  have hdiv : (∑i : RootIndex n,potential (u i))/(65536+32/α)≤
      classicalAction α V (rootedSection n V u):=(div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hd)
  have hp:=mul_le_mul_of_nonneg_left hdiv hβ.le
  have hj:=jointCost_ge_classicalAction hβ.le hα.le V (rootedSection n V u)
  have he : β*((∑i : RootIndex n,potential (u i))/(65536+32/α))=
      β*(65536+32/α)⁻¹*(∑i : RootIndex n,potential (u i)) := by ring
  rw [he] at hp
  simp only [rootedWeight,ContinuousMap.coe_mk,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),rootedCost_apply]
  exact Real.exp_le_exp.mpr (by nlinarith only [hp,hj])

/-! ## Actual chart regularity and finite-volume Haar tangent -/

local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q:=by simpa only [star_trivial] using Quaternion.star_smul r q

abbrev Tangent (n : ℕ):=RootIndex n → Vector

def rootedChart (n : ℕ) (V : Field n) (A : Tangent n) : Field (doubleIndex n):=
  rootedSection n V (fun i=>expChart (A i))

lemma rootedChart_zero (n : ℕ) (V : Field n) : rootedChart n V 0=referenceLift V := by
  unfold rootedChart
  convert rootedSection_one n V using 2
  funext i
  simp only [Pi.zero_apply,expChart_zero,Pi.one_apply]

lemma gaugeFix_rootedChart (n : ℕ) (V : Field n) (A : Tangent n) :
    gaugeFix (rootedChart n V A)=rootedChart n V A := by
  exact SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField n _ _

lemma contDiff_quaternion_rootedChart (n : ℕ) (V : Field n) (e : Link 4 (doubleIndex n)) :
    ContDiff ℝ ω (fun A : Tangent n=>quaternion (rootedChart n V A e)) := by
  have hexp (i : RootIndex n) : ContDiff ℝ ω (fun A : Tangent n=>quaternion (expChart (A i))) := by
    simp only [quaternion_expChart]
    exact (contDiff_quaternion_exp.comp imaginaryL.contDiff).comp (contDiff_apply ℝ (fun _ => Vector) i)
  obtain ⟨s,rfl⟩:=(blockIndexEquiv 4 n).surjective e
  rcases s with (i|i)|j
  · simp only [rootedChart,rootedSection,blockIndexEquiv_first,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_first,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply]
    exact contDiff_const
  · simp only [rootedChart,rootedSection,blockIndexEquiv_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_second,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_first,Pi.one_apply,inv_one,one_mul,Pi.mul_apply,
      quaternion_mul]
    exact (hexp (.inl i)).mul contDiff_const
  · simp only [rootedChart,rootedSection,blockIndexEquiv_unused,
      SU2WilsonAssembly.ScaleTwo.TreeGauge.sectionField,SU2WilsonAssembly.ScaleTwo.chart_unused]
    by_cases hj : IsTree j.val
    · simp only [SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_tree n (1,1) _ j hj,Pi.one_apply]
      exact contDiff_const
    · simp only [SU2WilsonAssembly.ScaleTwo.TreeGauge.rawJoin_cotree n (1,1) _ j hj,Pi.mul_apply,
        quaternion_mul]
      exact (hexp (.inr ⟨j,hj⟩)).mul contDiff_const

lemma contDiff_mean_rootedChart (n : ℕ) (V : Field n) (l : Link 4 n) :
    ContDiff ℝ ω (fun A : Tangent n=>mean (rootedChart n V A) l) := by
  unfold mean
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro ε _
  simp only [path_eq_gaugeFix_pair,gaugeFix_rootedChart,quaternion_mul]
  exact (contDiff_quaternion_rootedChart n V _).mul (contDiff_quaternion_rootedChart n V _)

lemma contDiff_action_rootedChart (n : ℕ) (V : Field n) :
    ContDiff ℝ ω (fun A : Tangent n=>SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (rootedChart n V A)) := by
  simp only [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  apply ContDiff.sum
  intro p _
  have hh : ContDiff ℝ ω (fun A : Tangent n=>quaternion (holonomy (fun i=>rootedChart n V A (linkAt p i)))) := by
    have h0:=contDiff_quaternion_rootedChart n V (linkAt p 0)
    have h1:=contDiff_quaternion_rootedChart n V (linkAt p 1)
    have h2 : ContDiff ℝ ω (fun A : Tangent n=>star (quaternion (rootedChart n V A (linkAt p 2)))):=
      (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (contDiff_quaternion_rootedChart n V (linkAt p 2))
    have h3 : ContDiff ℝ ω (fun A : Tangent n=>star (quaternion (rootedChart n V A (linkAt p 3)))):=
      (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (contDiff_quaternion_rootedChart n V (linkAt p 3))
    simpa only [holonomy,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star] using
      ((h0.mul h1).mul h2).mul h3
  simp only [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re]
  exact contDiff_const.sub (realCLM.contDiff.comp hh)

def chartClassicalAction (n : ℕ) (α : ℝ) (V : Field n) (A : Tangent n) : ℝ:=
  classicalAction α V (rootedChart n V A)

lemma contDiffAt_chartClassicalAction (n : ℕ) (α : ℝ) (V : Field n) :
    ContDiffAt ℝ ω (chartClassicalAction n α V) 0 := by
  have hN (l : Link 4 n) : mean (rootedChart n V 0) l≠0 := by
    rw [rootedChart_zero,mean_referenceLift]
    intro hz
    have h:=norm_quaternion (V l)
    rw [hz,norm_zero] at h
    norm_num at h
  have hp (l : Link 4 n) : ContDiffAt ℝ ω (fun A : Tangent n=>softGap V (rootedChart n V A) l) 0 := by
    have hm:=contDiff_mean_rootedChart n V l
    exact (hm.contDiffAt.norm ℝ (hN l)).sub ((contDiff_const.inner ℝ hm).contDiffAt)
  unfold chartClassicalAction classicalAction softPenalty
  exact (contDiff_action_rootedChart n V).contDiffAt.add (contDiffAt_const.mul (ContDiffAt.sum fun l _=>hp l))


/-- The genuine second directional derivative of the actual classical action. -/
def tangentAction (n : ℕ) (α : ℝ) (V : Field n) (A : Tangent n) : ℝ:=
  deriv (deriv (fun t : ℝ=>chartClassicalAction n α V (t • A))) 0/2

lemma chartClassicalAction_zero (n : ℕ) (α : ℝ) (V : Field n) :
    chartClassicalAction n α V 0=4*SU2WilsonAssembly.ScaleTwo.totalAction n V := by
  rw [chartClassicalAction,rootedChart_zero,classicalAction_referenceLift]

lemma chartClassicalAction_nonneg {α : ℝ} (hα : 0≤α) (n : ℕ) (V : Field n) (A : Tangent n) :
    0≤chartClassicalAction n α V A := by
  exact add_nonneg (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ _)
    (mul_nonneg hα (softPenalty_nonneg _ _))

lemma tendsto_classical_tangent {α : ℝ} (hα : 0<α) (n : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : Tangent n) :
    Tendsto (fun t : ℝ=>(t^2)⁻¹*chartClassicalAction n α V (t • A)) (𝓝[Set.Ioi (0:ℝ)] 0)
      (𝓝 (tangentAction n α V A)) := by
  have hf : ContDiffAt ℝ 2 (chartClassicalAction n α V) (0:Tangent n):=
    (contDiffAt_chartClassicalAction n α V).of_le (by simp)
  have hg : ContDiffAt ℝ 2 (fun t : ℝ=>t • A) 0:=by fun_prop
  have hf' : ContDiffAt ℝ 2 (chartClassicalAction n α V) ((fun t : ℝ=>t • A) 0):=by
    simpa only [zero_smul] using hf
  have hc:=hf'.comp 0 hg
  have h0 : chartClassicalAction n α V 0=0:=by rw [chartClassicalAction_zero,hV,mul_zero]
  have hmin : IsLocalMin (fun t : ℝ=>chartClassicalAction n α V (t • A)) 0 := by
    change ∀ᶠt : ℝ in 𝓝 (0:ℝ),chartClassicalAction n α V ((0:ℝ) • A)≤chartClassicalAction n α V (t • A)
    filter_upwards [] with t
    rw [zero_smul,h0]
    exact chartClassicalAction_nonneg hα.le n V _
  exact SU2HaarLaplace.tendsto_div_sq_of_contDiffAt hc
    (by simpa only [zero_smul] using h0) hmin.deriv_eq_zero

lemma tendsto_mean_norm_rootedChart (n : ℕ) (V : Field n) (A : Tangent n) (l : Link 4 n) :
    Tendsto (fun t : ℝ=>‖mean (rootedChart n V (t • A)) l‖) (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (1:ℝ)) := by
  have hs : Tendsto (fun t : ℝ=>t • A) (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (0:Tangent n)):=by
    simpa only [zero_smul,id_eq] using
      ((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 (0:ℝ)) (𝓝 0)).smul
        (tendsto_const_nhds : Tendsto (fun _ : ℝ=>A) (𝓝 0) (𝓝 A))).mono_left nhdsWithin_le_nhds
  have h:=(contDiff_mean_rootedChart n V l).continuous.continuousAt.tendsto.comp hs
  simpa only [rootedChart_zero,mean_referenceLift,norm_quaternion,Function.comp_apply] using h.norm

lemma tendsto_normalizer_tangent {α : ℝ} (hα : 0≤α) (n : ℕ) (V : Field n) (A : Tangent n) :
    Tendsto (fun t : ℝ=>∑l : Link 4 n,radialRemainder (α*(t^2)⁻¹) ‖mean (rootedChart n V (t • A)) l‖)
      (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (0:ℝ)) := by
  have hi (l : Link 4 n) :
      Tendsto (fun t : ℝ=>radialRemainder (α*(t^2)⁻¹) ‖mean (rootedChart n V (t • A)) l‖)
        (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (0:ℝ)) :=
    tendsto_radialRemainder_zero _ _
      (Filter.Eventually.of_forall (fun t=>mul_nonneg hα (inv_nonneg.mpr (sq_nonneg t))))
      (Filter.Eventually.of_forall (fun _=>norm_mean_le _ _))
      (tendsto_mean_norm_rootedChart n V A l)
  simpa only [sum_const_zero] using tendsto_finsetSum univ (fun l _=>hi l)

lemma tendsto_rootedCost_tangent {α : ℝ} (hα : 0<α) (n : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : Tangent n) :
    Tendsto (fun t : ℝ=>rootedCost n ((t^2)⁻¹) α V (fun i=>expChart (t • A i)))
      (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (tangentAction n α V A)) := by
  have h:=(tendsto_classical_tangent hα n V hV A).add (tendsto_normalizer_tangent hα.le n V A)
  simp only [add_zero] at h
  convert h using 1
  funext t
  rw [rootedCost_apply]
  have he:=jointCost_sub_classicalAction ((t^2)⁻¹) α V (rootedChart n V (t • A))
  change jointCost ((t^2)⁻¹) α V (rootedChart n V (t • A))=
    (t^2)⁻¹*chartClassicalAction n α V (t • A)+_
  unfold chartClassicalAction
  linarith only [he]

/-- The tangent limit is discharged for the actual Wilson action, every ordered path and every Z factor. -/
lemma tendsto_rootedWeight_tangent {α : ℝ} (hα : 0<α) (n : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : Tangent n) :
    Tendsto (fun t : ℝ=>rootedWeight n ((t^2)⁻¹) α V (fun i=>expChart (t • A i)))
      (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (Real.exp (-tangentAction n α V A))) :=
  (tendsto_rootedCost_tangent hα n V hV A).neg.rexp

/-- Fixed finite volume, actual one-step normalized Haar asymptotic around any flat retained field.
No convergence rate uniform in volume is asserted. -/
theorem tendsto_relativeDensity_flat_scaled {α : ℝ} (hα : 0<α) (n : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    Tendsto (fun t : ℝ=>(t^Module.finrank ℝ (Tangent n))⁻¹*relativeDensity n 0 ((t^2)⁻¹) α V)
      (𝓝[Set.Ioi (0:ℝ)] 0)
      (𝓝 (productJacobian (0:Tangent n)*(∫A : Tangent n,Real.exp (-tangentAction n α V A)))) := by
  have hc : 0<(65536+32/α)⁻¹:=by positivity
  have h:=SU2HaarLaplace.tendsto_scaled_integral (fun β=>rootedWeight n β α V) hc
    (fun β hβ u=>rootedWeight_potential_bound hα hβ n V u) (tangentAction n α V)
    (fun A=>tendsto_rootedWeight_tangent hα n V hV A)
  simpa only [relativeDensity_eq_rootedIntegral] using h


lemma tangentAction_eq_hessian (n : ℕ) (α : ℝ) (V : Field n) (A : Tangent n) :
    tangentAction n α V A=(1/2:ℝ)*(iteratedFDeriv ℝ 2 (chartClassicalAction n α V) 0) (fun _ : Fin 2=>A) := by
  unfold tangentAction
  rw [SU2HaarLaplace.deriv2_ray_eq_hessian
    ((contDiffAt_chartClassicalAction n α V).of_le (by simp)) A]
  ring

@[fun_prop] lemma continuous_tangentAction (n : ℕ) (α : ℝ) (V : Field n) :
    Continuous (tangentAction n α V) := by
  have he : tangentAction n α V=(fun A : Tangent n=>
      (1/2:ℝ)*(iteratedFDeriv ℝ 2 (chartClassicalAction n α V) 0) (fun _ : Fin 2=>A)):=
    funext (fun A=>tangentAction_eq_hessian n α V A)
  rw [he]
  exact continuous_const.mul ((iteratedFDeriv ℝ 2 (chartClassicalAction n α V) 0).cont.comp
    (continuous_pi (fun _=>continuous_id)))

/-- Coercivity of the genuine Hessian, before volume and every flat retained holonomy. -/
theorem tangentAction_lower {α : ℝ} (hα : 0<α) (n : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : Tangent n) :
    (2/(Real.pi^2*(65536+32/α)))*SU2HaarLaplace.coordinateMass A≤tangentAction n α V A := by
  let C : ℝ:=65536+32/α
  have hC : 0<C:=by dsimp only [C];positivity
  have hl : ∀ᶠt : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0,
      (2/(Real.pi^2*C))*SU2HaarLaplace.coordinateMass A≤(t^2)⁻¹*chartClassicalAction n α V (t • A) := by
    filter_upwards [self_mem_nhdsWithin,
      (SU2HaarLaplace.logDomain_smul_eventually A).filter_mono nhdsWithin_le_nhds] with t ht hdom
    change 0<t at ht
    have he:=SU2HaarLaplace.coordinatePotential_expChart_lower hdom
    rw [SU2HaarLaplace.coordinateMass_smul] at he
    have hd:=rootedDistance_le_action hα V (rootedChart n V (t • A))
    rw [rootedChart,rootedDistance_rootedSection] at hd
    have h : (2/Real.pi^2)*(t^2*SU2HaarLaplace.coordinateMass A)≤
        C*chartClassicalAction n α V (t • A):=he.trans hd
    have hp:=mul_le_mul_of_nonneg_left h
      (div_nonneg (inv_nonneg.mpr (sq_nonneg t)) hC.le)
    have h0 : ((t^2)⁻¹/C)*((2/Real.pi^2)*(t^2*SU2HaarLaplace.coordinateMass A))=
        (2/(Real.pi^2*C))*SU2HaarLaplace.coordinateMass A := by
      field_simp [ne_of_gt ht,ne_of_gt hC,Real.pi_ne_zero]
    have h1 : ((t^2)⁻¹/C)*(C*chartClassicalAction n α V (t • A))=
        (t^2)⁻¹*chartClassicalAction n α V (t • A) := by
      field_simp [ne_of_gt hC]
    rwa [h0,h1] at hp
  exact ge_of_tendsto (tendsto_classical_tangent hα n V hV A) hl


/-- The exact tangent is bounded above as well, with no background or volume dependence in the coefficient. -/
theorem tangentAction_upper {α : ℝ} (hα : 0<α) (n : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (A : Tangent n) :
    tangentAction n α V A≤(256+α/8)*SU2HaarLaplace.coordinateMass A := by
  have he (B : Tangent n) : (∑i : RootIndex n,potential (expChart (B i)))≤
      SU2HaarLaplace.coordinateMass B/2 := by
    have hi (i : RootIndex n) : potential (expChart (B i))≤‖B i‖^2/2 := by
      rw [potential_expChart]
      linarith only [Real.one_sub_sq_div_two_le_cos (x:=‖B i‖)]
    simpa only [SU2HaarLaplace.coordinateMass,sum_div] using
      sum_le_sum (fun i (_ : i∈(univ : Finset (RootIndex n)))=>hi i)
  have hl : ∀ᶠt : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0,
      (t^2)⁻¹*chartClassicalAction n α V (t • A)≤(256+α/8)*SU2HaarLaplace.coordinateMass A := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
    have hH:=(flat_classicalAction_comparison hα V hV (rootedChart n V (t • A))).2
    rw [rootedChart,rootedDistance_rootedSection] at hH
    have hm:=mul_le_mul_of_nonneg_left (he (t • A))
      (show 0≤512+α/4 by positivity)
    rw [SU2HaarLaplace.coordinateMass_smul] at hm
    have hp:=mul_le_mul_of_nonneg_left (hH.trans hm) (inv_nonneg.mpr (sq_nonneg t))
    have hx : (t^2)⁻¹*((512+α/4)*(t^2*SU2HaarLaplace.coordinateMass A/2))=
        (256+α/8)*SU2HaarLaplace.coordinateMass A := by
      field_simp [ne_of_gt ht]
      ring
    rw [hx] at hp
    exact hp
  exact le_of_tendsto (tendsto_classical_tangent hα n V hV A) hl

lemma integrable_tangent_density {α : ℝ} (hα : 0<α) (n : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    Integrable (fun A : Tangent n=>Real.exp (-tangentAction n α V A)) := by
  have hc : 0<2/(Real.pi^2*(65536+32/α)):=by positivity
  have hi:=SU2HaarLaplace.integrable_coordinate_gaussian (ι:=RootIndex n) hc
  apply hi.mono' ((continuous_tangentAction n α V).neg.rexp.aestronglyMeasurable)
  exact ae_of_all _ (fun A=>by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by
      simpa only [neg_mul,Pi.neg_apply] using (neg_le_neg (tangentAction_lower hα n V hV A))))

/-- The finite tangent integral is taken in the exact product Lebesgue coordinates. -/
def tangentPartition (n : ℕ) (α : ℝ) (V : Field n) : ℝ:=
  ∫A : Tangent n,Real.exp (-tangentAction n α V A)

lemma tangentPartition_pos {α : ℝ} (hα : 0<α) (n : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) : 0<tangentPartition n α V :=
  integral_exp_pos (integrable_tangent_density hα n V hV)


/-- The actual flat-background entropy has the corresponding exact tangent-integral ratio.
The volume is fixed before the limit; no determinant sign is assumed. -/
theorem tendsto_generatedFreeEnergy_flat {α : ℝ} (hα : 0<α) (n : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    Tendsto (fun t : ℝ=>generatedFreeEnergy n 0 ((t^2)⁻¹) α V)
      (𝓝[Set.Ioi (0:ℝ)] 0)
      (𝓝 (-Real.log (tangentPartition n α V/tangentPartition n α 1))) := by
  have h1 : SU2WilsonAssembly.ScaleTwo.totalAction n (1:Field n)=0:=SU2WilsonAveragedLimit.action_one n
  have hZV:=tangentPartition_pos hα n V hV
  have hZ1:=tangentPartition_pos hα n (1:Field n) h1
  have hJ : 0<productJacobian (0:Tangent n):=productJacobian_pos (by
    intro i _
    simpa only [Pi.zero_apply,Metric.mem_ball,dist_self] using Real.pi_pos)
  have hv:=tendsto_relativeDensity_flat_scaled hα n V hV
  have hi:=tendsto_relativeDensity_flat_scaled hα n (1:Field n) h1
  have hr:=hv.div hi (mul_pos hJ hZ1).ne'
  change Tendsto _ _ (𝓝 ((productJacobian (0:Tangent n)*tangentPartition n α V)/
    (productJacobian (0:Tangent n)*tangentPartition n α 1))) at hr
  rw [mul_div_mul_left _ _ hJ.ne'] at hr
  have hR : Tendsto (fun t : ℝ=>relativeDensity n 0 ((t^2)⁻¹) α V/relativeDensity n 0 ((t^2)⁻¹) α 1)
      (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (tangentPartition n α V/tangentPartition n α 1)) := by
    apply hr.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
    exact mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero _ ht.ne'))
  exact (hR.log (div_pos hZV hZ1).ne').neg


/-- Eventual nonnegative actual flat free energy requires this exact tangent-integral comparison. -/
theorem tangentPartition_le_of_eventual_nonnegative {α : ℝ} (hα : 0<α) (n : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (hG : ∀ᶠβ : ℝ in atTop,0≤generatedFreeEnergy n 0 β α V) :
    tangentPartition n α V≤tangentPartition n α 1 := by
  have hβ : Tendsto (fun t : ℝ=>(t^2)⁻¹) (𝓝[Set.Ioi (0:ℝ)] 0) atTop := by
    simpa only [Function.comp_def,inv_pow] using
      (tendsto_pow_atTop (α:=ℝ) (by decide : (2:ℕ)≠0)).comp tendsto_inv_nhdsGT_zero
  have hl:=ge_of_tendsto (tendsto_generatedFreeEnergy_flat hα n V hV) (hβ.eventually hG)
  have hZV:=tangentPartition_pos hα n V hV
  have hZ1:=tangentPartition_pos hα n (1:Field n) (SU2WilsonAveragedLimit.action_one n)
  have he:=Real.exp_le_exp.mpr (show Real.log (tangentPartition n α V/tangentPartition n α 1)≤0 by linarith only [hl])
  rw [Real.exp_log (div_pos hZV hZ1),Real.exp_zero] at he
  simpa only [one_mul] using (div_le_iff₀ hZ1).mp he

/-- A reversed tangent-integral inequality would refute any eventual nonnegative flat-field bound. -/
theorem frequently_negative_of_tangentPartition_lt {α : ℝ} (hα : 0<α) (n : ℕ)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (hZ : tangentPartition n α 1<tangentPartition n α V) :
    ∃ᶠβ : ℝ in atTop,generatedFreeEnergy n 0 β α V<0 := by
  by_contra h
  have hG : ∀ᶠβ : ℝ in atTop,0≤generatedFreeEnergy n 0 β α V := by
    simpa only [not_lt] using Filter.not_frequently.mp h
  exact not_lt_of_ge (tangentPartition_le_of_eventual_nonnegative hα n V hV hG) hZ

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRooted
