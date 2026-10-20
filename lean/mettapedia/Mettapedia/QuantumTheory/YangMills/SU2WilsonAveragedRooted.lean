import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedEntropy
import Mettapedia.QuantumTheory.YangMills.SU2HaarLaplace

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

These identities supply fluctuation coordinates and domination. They do
not cancel the identity-reference entropy or assert a convergence rate
uniform in volume or depth.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Finset MeasureTheory
open scoped Classical Quaternion InnerProductSpace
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
    simp only [F,ContinuousMap.coe_mk,historyCost_zero,jointCost_gaugeFix]
  exact integral_rootedSection n V F hF

/-- A global dominating bound for the actual finite-parameter normalized kernel.
The positive coefficient precedes volume and every retained field. -/
theorem rootedWeight_gaussian_bound {α β : ℝ} (hα : 0<α) (hβ : 0<β)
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
end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRooted
