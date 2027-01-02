import Mettapedia.QuantumTheory.YangMills.WilsonFieldPartition
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFiniteEnergy

/-!
# Regular boundaries and normalized Wilson bad insertions

A strictly regular Cartan exterior on a four-dimensional torus can force a
plaquette into the transition region of the prescribed smooth cutoff. The
one-link Wilson conditional is exact, including its Haar normalizer. This
local test distinguishes a conditional bad insertion from a small connected
activity with separately charged boundary interactions.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 65536
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonActivityBoundary
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedKernel SU2WilsonAveragedFiniteEnergy WilsonFieldPartition
open Mettapedia.Analysis.PolynomialCutoff SU2WilsonAveragedLinearization WilsonBlockElimination
open SU2WilsonAveragedHessian SU2WilsonAveragedNormalizer SU2WilsonAveragedDissipation

abbrev volumeIndex : ℕ := WilsonDyadicGeometry.doubleIndex 1
abbrev Torus := Site 4 volumeIndex
abbrev Field := Link 4 volumeIndex→SU2

@[simp] private lemma mod_eight_val_mk (n : ℕ) (h : n<8) : (⟨n,h⟩ : ZMod 8).val=n := rfl
@[simp] private lemma mod_eight_val_one : (1:ZMod 8).val=1 := by decide
@[simp] private lemma mod_eight_val_two : (2:ZMod 8).val=2 := by decide
@[simp] private lemma mod_eight_val_three : (3:ZMod 8).val=3 := by decide
@[simp] private lemma mod_eight_two_next : ((2:ZMod 8)+1).val=3 := by decide
@[simp] private lemma mod_eight_three_next : ((3:ZMod 8)+1).val=4 := by decide

def distinguishedLink : Link 4 volumeIndex := (0,0)

def plane (ν : Fin 4) (hν : 0<ν) : Plane 4 := ⟨(0,ν),hν⟩

/-- A period-four triangular Cartan profile on the side-eight torus. Every background plaquette is
identity, `r`, or its inverse; no large seam is hidden. -/
def background (r : SU2) : Field := fun e=>
  if e.2=0 then if (e.1 1).val%4=1 then r else if (e.1 1).val%4=3 then r⁻¹ else 1 else 1

def updated (r v : SU2) : Field := Function.update (background r) distinguishedLink v

def affected : Finset (Plaquette 4 volumeIndex) :=
  {(0,plane 1 (by decide)),(-step 1,plane 1 (by decide)),
   (0,plane 2 (by decide)),(-step 2,plane 2 (by decide)),
   (0,plane 3 (by decide)),(-step 3,plane 3 (by decide))}

lemma incident_mem_affected (p : Plaquette 4 volumeIndex)
    (hp : distinguishedLink∈support p) : p∈affected := by
  obtain ⟨i,_,hi⟩:=mem_image.mp hp
  rcases p with ⟨x,⟨⟨μ,ν⟩,hμν⟩⟩
  fin_cases i
  · have hm : μ=0 := congrArg Prod.snd hi
    have hx : x=0 := congrArg Prod.fst hi
    subst μ;subst x
    fin_cases ν <;> simp_all [affected,plane]
    all_goals exact (lt_irrefl (0:Fin 4) hμν).elim
  · have hv : ν=0 := congrArg Prod.snd hi
    subst ν
    exact (not_lt_of_ge (Fin.zero_le _) hμν).elim
  · have hm : μ=0 := congrArg Prod.snd hi
    have hx : x+step ν=0 := congrArg Prod.fst hi
    have he : x= -step ν := eq_neg_of_add_eq_zero_left hx
    subst μ;subst x
    fin_cases ν <;> simp_all [affected,plane]
    all_goals exact (lt_irrefl (0:Fin 4) hμν).elim
  · have hv : ν=0 := congrArg Prod.snd hi
    subst ν
    exact (not_lt_of_ge (Fin.zero_le _) hμν).elim

lemma holonomy_updated_of_not_mem (r v : SU2) (p : Plaquette 4 volumeIndex) (hp : p∉affected) :
    holonomy (fun i=>updated r v (linkAt p i))=holonomy (fun i=>background r (linkAt p i)) := by
  have he (i : Fin 4) : linkAt p i≠distinguishedLink := by
    intro h
    exact hp (incident_mem_affected p (mem_image.mpr ⟨i,mem_univ _,h⟩))
  unfold updated
  simp only [Function.update_of_ne (he _)]

lemma background_holonomy (r : SU2) (p : Plaquette 4 volumeIndex) :
    holonomy (fun i=>background r (linkAt p i))∈({1,r,r⁻¹}:Finset SU2) := by
  rcases p with ⟨x,⟨⟨μ,ν⟩,hμν⟩⟩
  fin_cases μ <;> fin_cases ν <;> try {simp at hμν}
  all_goals
    generalize hx : x (1:Fin 4)=a
    fin_cases a <;> norm_num [background,holonomy,linkAt,step,Pi.add_apply,hx,ZMod.val_add]
    all_goals dsimp only [ZMod.val];norm_num

lemma potential_inv (v : SU2) : potential v⁻¹=potential v := by
  simp only [Thermal.potential_eq,scalar_eq_quaternion_re,quaternion_inv_star,Quaternion.re_star]

lemma star_action (r v : SU2) :
    potential (v*r)+potential (v*r⁻¹)+4*potential v=
      2*potential r+(4+2*Thermal.scalar r)*potential v := by
  simp only [Thermal.potential_eq,scalar_eq_quaternion_re,quaternion_mul,
    quaternion_inv_star,Quaternion.re_mul,Quaternion.re_star,Quaternion.imI_star,
    Quaternion.imJ_star,Quaternion.imK_star]
  ring

@[simp] lemma step_ne_zero (ν : Fin 4) : (step ν : Torus)≠0 := by
  intro h
  have hh:=congrFun h ν
  have hz : (1:ZMod 8)≠0 := by decide
  exact hz (by simpa [step] using hh)

@[simp] lemma updated_at_origin (r v : SU2) : updated r v (0,0)=v := by
  simp [updated,distinguishedLink]

@[simp] lemma updated_nonzero_base (r v : SU2) (x : Torus) (μ : Fin 4) (hx : x≠0) :
    updated r v (x,μ)=background r (x,μ) := by
  unfold updated
  apply Function.update_of_ne
  intro h
  exact hx (congrArg Prod.fst h)

@[simp] lemma updated_nonzero_direction (r v : SU2) (x : Torus) (μ : Fin 4) (hμ : μ≠0) :
    updated r v (x,μ)=1 := by
  rw [updated,Function.update_of_ne (fun h=>hμ (congrArg Prod.snd h))]
  simp only [background,ite_eq_right hμ]

@[simp] lemma background_nonzero_direction (r : SU2) (x : Torus) (μ : Fin 4) (hμ : μ≠0) :
    background r (x,μ)=1 := by simp only [background,ite_eq_right hμ]

@[simp] lemma background_step (r : SU2) (ν : Fin 4) :
    background r (step ν,0)=if ν=1 then r else 1 := by
  by_cases hν : ν=1
  · subst ν
    norm_num [background,step]
  · simp [background,step,Ne.symm hν,hν]

@[simp] lemma background_negative_step (r : SU2) (ν : Fin 4) :
    background r (-step ν,0)=if ν=1 then r⁻¹ else 1 := by
  by_cases hν : ν=1
  · subst ν
    change (if (-1:ZMod 8).val%4=1 then r else if (-1:ZMod 8).val%4=3 then r⁻¹ else 1)=r⁻¹
    norm_num [show (-1:ZMod 8).val=7 by decide]
  · simp [background,Pi.neg_apply,step,Ne.symm hν,hν]

lemma updated_holonomy_origin (r v : SU2) (ν : Fin 4) (hν : 0<ν) :
    holonomy (fun i=>updated r v (linkAt (0,plane ν hν) i))=
      if ν=1 then v*r⁻¹ else v := by
  have hn : ν≠0 := ne_of_gt hν
  by_cases he : ν=1 <;> simp [holonomy,linkAt,plane,hn,he]

lemma updated_holonomy_negative (r v : SU2) (ν : Fin 4) (hν : 0<ν) :
    holonomy (fun i=>updated r v (linkAt (-step ν,plane ν hν) i))=
      if ν=1 then r⁻¹*v⁻¹ else v⁻¹ := by
  have hn : ν≠0 := ne_of_gt hν
  by_cases he : ν=1 <;> simp [holonomy,linkAt,plane,hn,he]

private def affectedList : List (Plaquette 4 volumeIndex) :=
  [(0,plane 1 (by decide)),(-step 1,plane 1 (by decide)),
   (0,plane 2 (by decide)),(-step 2,plane 2 (by decide)),
   (0,plane 3 (by decide)),(-step 3,plane 3 (by decide))]

private lemma sum_affected (f : Plaquette 4 volumeIndex→ℝ) :
    ∑p∈affected,f p=
      f (0,plane 1 (by decide))+f (-step 1,plane 1 (by decide))+
      f (0,plane 2 (by decide))+f (-step 2,plane 2 (by decide))+
      f (0,plane 3 (by decide))+f (-step 3,plane 3 (by decide)) := by
  have hn : affectedList.Nodup := by decide
  have he : affectedList.toFinset=affected := rfl
  have h:=List.sum_toFinset f hn
  rw [he] at h
  simpa only [affectedList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc] using h

@[simp] lemma updated_one (r : SU2) : updated r 1=background r := by
  have he : background r distinguishedLink=1 := by simp [background,distinguishedLink]
  unfold updated
  rw [←he,Function.update_eq_self]

@[simp] lemma potential_one : potential (1:SU2)=0 := by
  simp [Thermal.potential_eq,scalar_eq_quaternion_re]

/-- The complete lattice Wilson action reduces to this exact one-link
conditional. All plaquettes outside the six incident ones remain. -/
theorem updated_action (r v : SU2) :
    SU2WilsonAssembly.ScaleTwo.totalAction volumeIndex (updated r v)=
      SU2WilsonAssembly.ScaleTwo.totalAction volumeIndex (background r)+
        (4+2*Thermal.scalar r)*potential v := by
  let D:=fun p : Plaquette 4 volumeIndex=>potential (holonomy (fun i=>updated r v (linkAt p i)))-
    potential (holonomy (fun i=>updated r 1 (linkAt p i)))
  have hz (p : Plaquette 4 volumeIndex) (hp : p∉affected) : D p=0 := by
    dsimp only [D]
    rw [holonomy_updated_of_not_mem r v p hp,updated_one,sub_self]
  have hs : (∑p : Plaquette 4 volumeIndex,D p)=∑p∈affected,D p :=
    (sum_subset (subset_univ affected) (fun p _ hp=>hz p hp)).symm
  have hneg : potential (r⁻¹*v⁻¹)=potential (v*r) := by
    rw [show r⁻¹*v⁻¹=(v*r)⁻¹ by group,potential_inv]
  have hb : (∑p∈affected,D p)=(4+2*Thermal.scalar r)*potential v := by
    rw [sum_affected]
    simp only [D,updated_holonomy_origin,updated_holonomy_negative]
    norm_num only [Fin.isValue,ite_true,ite_false,one_mul,mul_one,inv_one,
      potential_one,potential_inv,hneg,sub_zero,
      show (2:Fin 4)≠1 by decide,show (3:Fin 4)≠1 by decide]
    nlinarith only [star_action r v]
  have hd : SU2WilsonAssembly.ScaleTwo.totalAction volumeIndex (updated r v)-
      SU2WilsonAssembly.ScaleTwo.totalAction volumeIndex (background r)=∑p : Plaquette 4 volumeIndex,D p := by
    simp only [SU2WilsonAssembly.ScaleTwo.totalAction_apply,D,updated_one,sum_sub_distrib]
  linarith only [hd,hs,hb]

/-- The exterior is regular everywhere, including the periodic seam. -/
theorem background_regular (r : SU2) (p : Plaquette 4 volumeIndex) :
    ‖quaternion (holonomy (fun i=>background r (linkAt p i)))-1‖≤‖quaternion r-1‖ := by
  have h:=background_holonomy r p
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h|h|h
  · rw [h,quaternion_one,sub_self,norm_zero]
    exact norm_nonneg _
  · rw [h]
  · rw [h]
    simpa only [inv_one,quaternion_one] using (norm_quaternion_inv_difference r 1).le

@[fun_prop] lemma continuous_updated (r : SU2) : Continuous (updated r) := by
  unfold updated
  exact continuous_const.update distinguishedLink continuous_id

/-- The reference denominator is the actual Wilson regional integral. -/
def conditionalWeight (β : ℝ) (r : SU2) : C(SU2,ℝ) :=
  (SU2WilsonAveragedBlock.wilsonDensity 1 β).comp ⟨updated r,continuous_updated r⟩

private lemma wilsonDensity_eq_exp_action (n : ℕ) (β : ℝ)
    (U : SU2WilsonAveragedBlock.Field (WilsonDyadicGeometry.doubleIndex n)) :
    SU2WilsonAveragedBlock.wilsonDensity n β U=
      Real.exp (-β*SU2WilsonAssembly.ScaleTwo.totalAction (WilsonDyadicGeometry.doubleIndex n) U) := by
  have he (p : Plaquette 4 (WilsonDyadicGeometry.doubleIndex n)) :
      (SU2BoundaryResponse.model (WilsonDyadicGeometry.doubleIndex n) univ).φ p = SU2BoundaryResponse.plaquetteEnergy := by
    simp only [SU2BoundaryResponse.model, InhomogeneousWilsonCrossing.Model.masked,
      Finset.mem_univ, ite_true]
  change (∏ p : Plaquette 4 (WilsonDyadicGeometry.doubleIndex n), Real.exp (-β * StrongCouplingCrossing.potential
    ((SU2BoundaryResponse.model (WilsonDyadicGeometry.doubleIndex n) univ).φ p) p U)) = _
  rw [← Real.exp_sum, SU2WilsonAssembly.ScaleTwo.totalAction_apply, mul_sum]
  refine congrArg Real.exp (sum_congr rfl ?_)
  intro p _
  rw [he]
  rfl

@[simp] lemma conditionalWeight_apply (β : ℝ) (r v : SU2) :
    conditionalWeight β r v=Real.exp (-β*SU2WilsonAssembly.ScaleTwo.totalAction volumeIndex (updated r v)) := by
  simp only [conditionalWeight,ContinuousMap.comp_apply,ContinuousMap.coe_mk,wilsonDensity_eq_exp_action]

/-- Full Haar normalization, with the exterior action retained in its
scalar vacuum factor before normalized expectations cancel it. -/
theorem conditionalWeight_eq (β : ℝ) (r : SU2) :
    conditionalWeight β r=
      Real.exp (-β*(SU2WilsonAssembly.ScaleTwo.totalAction volumeIndex (background r)+
        (4+2*Thermal.scalar r))) • weight (β*(4+2*Thermal.scalar r)) 1 := by
  apply ContinuousMap.ext
  intro v
  simp only [conditionalWeight_apply,ContinuousMap.coe_mk,ContinuousMap.smul_apply,smul_eq_mul,
    weight,pairing_eq_re,star_one,mul_one,←scalar_eq_quaternion_re]
  rw [updated_action,Thermal.potential_eq,←Real.exp_add]
  refine congrArg Real.exp ?_
  ring

lemma conditional_expectation_eq_kernel (β : ℝ) (r : SU2) (F : C(SU2,ℝ)) :
    expectation volume (conditionalWeight β r) F=
      ∫v : SU2,F v*rho (β*(4+2*Thermal.scalar r)) 1 v := by
  rw [conditionalWeight_eq,expectation_smul_density volume _ _ (Real.exp_pos _).ne']
  simp only [expectation,rho,←mul_div_assoc,integral_div,Z,mul_comm]

/-- The selected positive Wilson plaquette in the actual lattice field. -/
def selectedPotential (r : SU2) : C(SU2,ℝ) :=
  ⟨fun v=>potential (holonomy (fun i=>updated r v (linkAt (0,plane 1 (by decide)) i))),by
    apply potential.continuous.comp
    unfold holonomy
    fun_prop⟩

lemma selectedPotential_eq (r v : SU2) : selectedPotential r v=potential (v*r⁻¹) := by
  simp only [selectedPotential,ContinuousMap.coe_mk,updated_holonomy_origin,ite_true]

/-- A normalized elementary insertion, with the complete Wilson regional
reference denominator and the prescribed six-plaquette cell cutoff. -/
def cellBadMark (θ : ℝ) (r : SU2) : C(SU2,ℝ) :=
  ⟨fun v=>1-cellGood θ 0 (updated r v),
    continuous_const.sub ((continuous_cellGood θ 0).comp (continuous_updated r))⟩

def badActivity (β θ : ℝ) (r : SU2) : ℝ :=
  expectation volume (conditionalWeight β r) (cellBadMark θ r)

/-- The regional source ratio uses the same actual Wilson denominator. -/
def sourceMark (β t : ℝ) (r : SU2) : C(SU2,ℝ) :=
  ⟨fun v=>Real.exp (t*β*selectedPotential r v),
    (continuous_const.mul (selectedPotential r).continuous).rexp⟩

def sourceRatio (β t : ℝ) (r : SU2) : ℝ :=
  expectation volume (conditionalWeight β r) (sourceMark β t r)

lemma shifted_chord_lower (r v : SU2) :
    ‖quaternion r-1‖≤‖quaternion v-1‖+‖quaternion (v*r⁻¹)-1‖ := by
  have hi : ‖quaternion r⁻¹-1‖=‖quaternion r-1‖ := by
    simpa only [inv_one,quaternion_one] using norm_quaternion_inv_difference r 1
  have hm : ‖quaternion (v*r⁻¹)-quaternion r⁻¹‖=‖quaternion v-1‖ := by
    simpa only [one_mul,quaternion_one] using norm_quaternion_mul_const_difference v 1 r⁻¹
  have ht : ‖quaternion r⁻¹-1‖≤‖quaternion r⁻¹-quaternion (v*r⁻¹)‖+‖quaternion (v*r⁻¹)-1‖ := by
    convert norm_add_le (quaternion r⁻¹-quaternion (v*r⁻¹)) (quaternion (v*r⁻¹)-1) using 1
    congr 1
    abel
  rwa [norm_sub_rev (quaternion r⁻¹) (quaternion (v*r⁻¹)),hm,hi] at ht

lemma selected_chord_near {θ : ℝ} (_hθ : 0<θ) (r v : SU2)
    (hr : ‖quaternion r-1‖=7*θ/8) (hv : ‖quaternion v-1‖≤θ/16) :
    13*θ/16≤‖quaternion (v*r⁻¹)-1‖ := by
  have h:=shifted_chord_lower r v
  rw [hr] at h
  linarith only [h,hv]

lemma cellBadMark_nonneg (θ : ℝ) (r v : SU2) : 0≤cellBadMark θ r v :=
  sub_nonneg.mpr (cellGood_bounds θ 0 (updated r v)).2

lemma cellBadMark_half_near {θ : ℝ} (hθ : 0<θ) (r v : SU2)
    (hr : ‖quaternion r-1‖=7*θ/8) (hv : ‖quaternion v-1‖≤θ/16) :
    (1/2:ℝ)≤cellBadMark θ r v := by
  have hx:=selected_chord_near hθ r v hr hv
  have hx2:=mul_self_le_mul_self (show 0≤13*θ/16 by positivity) hx
  have hc:=radial_le_half hθ (quaternion (v*r⁻¹)-1) (by nlinarith only [hx2,sq_nonneg θ])
  have hp:=cellGood_le_plaquetteGood θ (0:Site 4 volumeIndex) (plane 1 (by decide)) (updated r v)
  rw [plaquetteGood,basedPlaquette_at_base (updated r v) (0,plane 1 (by decide))] at hp
  simp only [updated_holonomy_origin,ite_true,WilsonKineticCompletion.chord] at hp
  change 1/2≤1-cellGood θ 0 (updated r v)
  linarith only [hc,hp]

lemma selectedPotential_near {θ : ℝ} (hθ : 0<θ) (r v : SU2)
    (hr : ‖quaternion r-1‖=7*θ/8) (hv : ‖quaternion v-1‖≤θ/16) :
    θ^2/4≤selectedPotential r v := by
  have hx:=selected_chord_near hθ r v hr hv
  have hx2:=mul_self_le_mul_self (show 0≤13*θ/16 by positivity) hx
  rw [selectedPotential_eq]
  have hn:=norm_quaternion_sub_one_sq (v*r⁻¹)
  nlinarith only [hx2,hn,sq_nonneg θ]

private lemma pairing_one (v : SU2) : pairing v (1:ℍ)=Thermal.scalar v := by
  rw [pairing_eq_re,star_one,mul_one,scalar_eq_quaternion_re]
private lemma kernel_potential_source {κ : ℝ} (hκ : 0≤κ) :
    (∫v : SU2,Real.exp (κ*potential v/2)*rho κ 1 v)≤Real.exp 8 := by
  have h:=kernel_mismatch_exp_moment_le hκ (t:=1/2) (by norm_num) (by norm_num) (1:ℍ)
  simp only [norm_one,pairing_one,←Thermal.potential_eq] at h
  norm_num only [show (16:ℝ)*(1/2)=8 by norm_num] at h
  have he : (fun v : SU2=>Real.exp (κ*potential v/2)*rho κ 1 v)=
      (fun v : SU2=>Real.exp ((1/2)*κ*potential v)*rho κ 1 v) := by
    funext v
    rw [show κ*potential v/2=(1/2)*κ*potential v by ring]
  rw [he]
  exact h
private lemma kernel_lower_of_near (θ κ M : ℝ) (hθ : 0<θ) (hκ : 0≤κ)
    (hM : 0≤M) (f : C(SU2,ℝ)) (hf0 : ∀v,0≤f v)
    (hnear : ∀v,‖quaternion v-1‖≤θ/16→M≤f v) :
    M*(1-Real.exp (8-κ*θ^2/1024))≤∫v : SU2,f v*rho κ 1 v := by
  let c:=Real.exp (-κ*θ^2/1024)
  have hc : 0≤c := (Real.exp_pos _).le
  have hf (v : SU2) :
      (M-M*c*Real.exp (κ*potential v/2))*rho κ 1 v≤f v*rho κ 1 v := by
    apply mul_le_mul_of_nonneg_right _ (rho_pos κ 1 v).le
    by_cases hv : ‖quaternion v-1‖≤θ/16
    · exact (sub_le_self _ (by positivity)).trans (hnear v hv)
    · have hv' : θ/16≤‖quaternion v-1‖ := (lt_of_not_ge hv).le
      have hs:=mul_self_le_mul_self (show 0≤θ/16 by positivity) hv'
      have hn:=norm_quaternion_sub_one_sq v
      have hb : κ*θ^2/1024≤κ*potential v/2 := by
        have hh:=mul_le_mul_of_nonneg_left (show θ^2≤512*potential v by nlinarith only [hs,hn]) hκ
        nlinarith only [hh]
      have he : 1≤c*Real.exp (κ*potential v/2) := by
        dsimp only [c]
        rw [←Real.exp_add]
        exact Real.one_le_exp_iff.mpr (by linarith only [hb])
      have hm:=hf0 v
      have hh:=mul_le_mul_of_nonneg_left he hM
      nlinarith only [hh,hm]
  have hrho : Continuous (fun v : SU2 => ((κ, (1:ℍ)), v)) :=
    (continuous_const.prodMk continuous_const).prodMk continuous_id
  have hρ : Continuous (fun v : SU2 => rho κ 1 v) := by
    have h := continuous_rho.comp hrho
    exact h
  have hψ : Continuous (SU2WilsonBlockIntegration.potential : SU2→ℝ) :=
    SU2WilsonBlockIntegration.potential.continuous
  have hF : Continuous (fun v : SU2=>f v) := f.continuous
  have hI (f : SU2→ℝ) (hf : Continuous f) : Integrable f (volume:Measure SU2) :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun volume hf
  have hE:=kernel_potential_source hκ
  have hcalc :
      (∫v : SU2,(M-M*c*Real.exp (κ*potential v/2))*rho κ 1 v)=
      M-M*c*(∫v : SU2,Real.exp (κ*potential v/2)*rho κ 1 v) := by
    simp_rw [sub_mul,mul_assoc]
    rw [integral_sub (hI _ (by fun_prop)) (hI _ (by fun_prop)),
      integral_const_mul,integral_const_mul,integral_const_mul,integral_rho]
    ring
  have heq : Real.exp (8-κ*θ^2/1024)=c*Real.exp 8 := by
    dsimp only [c]
    rw [←Real.exp_add]
    congr 1
    ring
  rw [heq]
  calc
    M*(1-c*Real.exp 8)≤M-M*c*(∫v : SU2,Real.exp (κ*potential v/2)*rho κ 1 v) := by
      have h:=mul_le_mul_of_nonneg_left hE (show 0≤M*c by positivity)
      nlinarith only [h]
    _ = _ := hcalc.symm
    _ ≤ _ := integral_mono (hI _ (by fun_prop)) (hI _ (by fun_prop)) hf

private lemma kernel_tail_half {θ κ : ℝ} (hlarge : 16384≤κ*θ^2) :
    Real.exp (8-κ*θ^2/1024)≤1/2 := by
  have hb : 8-κ*θ^2/1024≤-8 := by linarith only [hlarge]
  have he : (2:ℝ)≤Real.exp 8 := by linarith [Real.add_one_le_exp (8:ℝ)]
  apply (Real.exp_le_exp.mpr hb).trans
  rw [Real.exp_neg]
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) he

private lemma kernel_lower_half (θ κ M : ℝ) (hθ : 0<θ) (hκ : 0≤κ)
    (hM : 0≤M) (hlarge : 16384≤κ*θ^2) (f : C(SU2,ℝ)) (hf0 : ∀v,0≤f v)
    (hnear : ∀v,‖quaternion v-1‖≤θ/16→M≤f v) :
    M/2≤∫v : SU2,f v*rho κ 1 v := by
  apply le_trans _ (kernel_lower_of_near θ κ M hθ hκ hM f hf0 hnear)
  have ht:=kernel_tail_half hlarge
  nlinarith only [mul_le_mul_of_nonneg_left ht hM]

lemma exists_regular_element {θ : ℝ} (hθ : 0<θ) (hθ1 : θ≤1) :
    ∃r : SU2,0≤Thermal.scalar r ∧ ‖quaternion r-1‖=7*θ/8 := by
  let q : ℍ:=⟨1-49*θ^2/128,(7*θ/8)*Real.sqrt (1-49*θ^2/256),0,0⟩
  have hsq:=mul_self_le_mul_self hθ.le hθ1
  have hs : 0≤1-49*θ^2/256 := by nlinarith only [hsq]
  have hnormSq : Quaternion.normSq q=1 := by
    rw [Quaternion.normSq_def']
    change (1-49*θ^2/128)^2+((7*θ/8)*Real.sqrt (1-49*θ^2/256))^2+0^2+0^2=1
    rw [mul_pow,Real.sq_sqrt hs]
    ring
  have hnorm : ‖q‖=1 := by
    rw [Quaternion.normSq_eq_norm_mul_self] at hnormSq
    nlinarith only [hnormSq,norm_nonneg q]
  let r : SU2:=⟨matrix q,matrix_mem q hnorm⟩
  have hqr : quaternion r=q := matrix_injective (matrix_quaternion r)
  have hr : Thermal.scalar r=1-49*θ^2/128 := by
    rw [scalar_eq_quaternion_re,hqr]
  refine ⟨r,by nlinarith only [hr,hsq],?_⟩
  have hn:=norm_quaternion_sub_one_sq r
  rw [Thermal.potential_eq,hr] at hn
  nlinarith only [hn,norm_nonneg (quaternion r-1),hθ]

private lemma conditional_scale_large {β θ : ℝ} (hβ : 0≤β) (r : SU2)
    (hr0 : 0≤Thermal.scalar r) (hwindow : 4096≤β*θ^2) :
    16384≤(β*(4+2*Thermal.scalar r))*θ^2 := by
  have hm:=mul_le_mul_of_nonneg_left (show (4:ℝ)≤4+2*Thermal.scalar r by linarith only [hr0])
    (mul_nonneg hβ (sq_nonneg θ))
  nlinarith only [hwindow,hm]

/-- A strictly regular exterior can give an order-one normalized bad
insertion at arbitrarily large thermal windows. No Gaussian law is used. -/
theorem badActivity_lower {β θ : ℝ} (hβ : 0≤β) (hθ : 0<θ) (r : SU2)
    (hr0 : 0≤Thermal.scalar r) (hr : ‖quaternion r-1‖=7*θ/8)
    (hwindow : 4096≤β*θ^2) : (1/4:ℝ)≤badActivity β θ r := by
  rw [badActivity,conditional_expectation_eq_kernel]
  have h:=kernel_lower_half θ (β*(4+2*Thermal.scalar r)) (1/2) hθ (by positivity)
    (by norm_num) (conditional_scale_large hβ r hr0 hwindow) (cellBadMark θ r)
    (cellBadMark_nonneg θ r) (fun v hv=>cellBadMark_half_near hθ r v hr hv)
  norm_num only [show ((1/2:ℝ)/2)=1/4 by norm_num] at h
  exact h

/-- The same actual conditional law has an explicit growing selected
Wilson source. The exterior and its regional normalizer are unchanged. -/
theorem sourceRatio_lower {β θ t : ℝ} (hβ : 0≤β) (hθ : 0<θ) (ht : 0≤t)
    (r : SU2) (hr0 : 0≤Thermal.scalar r) (hr : ‖quaternion r-1‖=7*θ/8)
    (hwindow : 4096≤β*θ^2) :
    Real.exp (t*β*θ^2/4)/2≤sourceRatio β t r := by
  rw [sourceRatio,conditional_expectation_eq_kernel]
  apply kernel_lower_half θ (β*(4+2*Thermal.scalar r)) (Real.exp (t*β*θ^2/4))
    hθ (by positivity) (Real.exp_pos _).le (conditional_scale_large hβ r hr0 hwindow)
  · intro v
    exact (Real.exp_pos _).le
  · intro v hv
    apply Real.exp_le_exp.mpr
    have h:=mul_le_mul_of_nonneg_left (selectedPotential_near hθ r v hr hv) (mul_nonneg ht hβ)
    nlinarith only [h]

theorem log_sourceRatio_lower {β θ t : ℝ} (hβ : 0≤β) (hθ : 0<θ) (ht : 0≤t)
    (r : SU2) (hr0 : 0≤Thermal.scalar r) (hr : ‖quaternion r-1‖=7*θ/8)
    (hwindow : 4096≤β*θ^2) :
    t*β*θ^2/4-Real.log 2≤Real.log (sourceRatio β t r) := by
  have h:=sourceRatio_lower hβ hθ ht r hr0 hr hwindow
  have hl:=Real.log_le_log (div_pos (Real.exp_pos _) (by norm_num : (0:ℝ)<2)) h
  simpa only [Real.log_div (Real.exp_pos _).ne' (by norm_num : (2:ℝ)≠0),Real.log_exp] using hl

/-- One actual periodic SU(2) background works for every nonnegative
source rate. All background plaquettes are strictly below the outer
regularity threshold. The physical plaquette source is not recentered. -/
theorem exists_regular_thermal_boundary {β p : ℝ} (hβ : 0<β) (hp : 64≤p)
    (hpβ : p≤Real.sqrt β) :
    let θ:=p/Real.sqrt β
    ∃r : SU2,(∀q : Plaquette 4 volumeIndex,
      ‖quaternion (holonomy (fun i=>background r (linkAt q i)))-1‖≤7*θ/8) ∧
      (1/4:ℝ)≤badActivity β θ r ∧
      (∀t : ℝ,0≤t→t*p^2/4-Real.log 2≤Real.log (sourceRatio β t r)) := by
  dsimp only
  let θ:=p/Real.sqrt β
  have hs : 0<Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hθ : 0<θ := div_pos (by linarith only [hp]) hs
  have hθ1 : θ≤1 := (div_le_one hs).mpr hpβ
  have he : β*θ^2=p^2 := by
    dsimp only [θ]
    rw [div_pow,Real.sq_sqrt hβ.le]
    field_simp
  have hw : 4096≤β*θ^2 := by rw [he];nlinarith only [hp]
  obtain ⟨r,hr0,hr⟩:=exists_regular_element hθ hθ1
  refine ⟨r,fun q=>(background_regular r q).trans_eq hr,badActivity_lower hβ.le hθ r hr0 hr hw,?_⟩
  intro t ht
  have h:=log_sourceRatio_lower hβ.le hθ ht r hr0 hr hw
  convert h using 1
  rw [mul_assoc t β (θ^2),he]

/-- The actual six-plaquette regional action, before its exterior-constant
factor is restored to the complete Wilson density. -/
def incidentAction (r : SU2) : C(SU2,ℝ) :=
  ∑p∈affected,(SU2WilsonAssembly.ScaleTwo.plaquetteAction p).comp ⟨updated r,continuous_updated r⟩

lemma incidentAction_eq (r v : SU2) :
    incidentAction r v=2*potential r+(4+2*Thermal.scalar r)*potential v := by
  simp only [incidentAction,ContinuousMap.sum_apply,ContinuousMap.comp_apply,
    ContinuousMap.coe_mk,SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
  rw [sum_affected]
  have hneg : potential (r⁻¹*v⁻¹)=potential (v*r) := by
    rw [show r⁻¹*v⁻¹=(v*r)⁻¹ by group,potential_inv]
  simp only [updated_holonomy_origin,updated_holonomy_negative]
  norm_num only [Fin.isValue,ite_true,ite_false,one_mul,mul_one,inv_one,
    potential_one,potential_inv,hneg,show (2:Fin 4)≠1 by decide,show (3:Fin 4)≠1 by decide]
  nlinarith only [star_action r v]

def incidentWeight (β : ℝ) (r : SU2) : C(SU2,ℝ) :=
  ⟨fun v=>Real.exp (-β*incidentAction r v),
    (continuous_const.mul (incidentAction r).continuous).rexp⟩

lemma incidentWeight_pos (β : ℝ) (r v : SU2) : 0 < incidentWeight β r v := Real.exp_pos _

/-- The omitted plaquettes give an explicit exterior factor, not an
adjustable regional normalization. -/
theorem conditionalWeight_eq_incident (β : ℝ) (r : SU2) :
    conditionalWeight β r=
      Real.exp (-β*(SU2WilsonAssembly.ScaleTwo.totalAction volumeIndex (background r)-2*potential r)) •
        incidentWeight β r := by
  apply ContinuousMap.ext
  intro v
  simp only [conditionalWeight_apply,incidentWeight,ContinuousMap.coe_mk,
    ContinuousMap.smul_apply,smul_eq_mul]
  rw [updated_action,incidentAction_eq,←Real.exp_add]
  refine congrArg Real.exp ?_
  ring

lemma incidentWeight_eq (β : ℝ) (r : SU2) :
    incidentWeight β r=Real.exp (-6*β) • weight (β*(4+2*Thermal.scalar r)) 1 := by
  apply ContinuousMap.ext
  intro v
  simp only [incidentWeight,ContinuousMap.coe_mk,ContinuousMap.smul_apply,smul_eq_mul,
    weight,pairing_eq_re,star_one,mul_one,←scalar_eq_quaternion_re]
  rw [incidentAction_eq,Thermal.potential_eq,Thermal.potential_eq,←Real.exp_add]
  congr 1
  ring

def regionalPartition (β : ℝ) (r : SU2) : ℝ := ∫v : SU2,incidentWeight β r v

lemma regionalPartition_pos (β : ℝ) (r : SU2) : 0<regionalPartition β r :=
  partition_pos volume _ (incidentWeight_pos β r)

/-- The reference-partition interface remains a ratio of actual regional
Haar integrals with the same variables and action convention. -/
def referencePartitionRatio (β : ℝ) (r : SU2) : ℝ :=
  regionalPartition β r/regionalPartition β 1

lemma referencePartitionRatio_pos (β : ℝ) (r : SU2) : 0<referencePartitionRatio β r :=
  div_pos (regionalPartition_pos β r) (regionalPartition_pos β 1)

lemma referencePartitionRatio_eq (β : ℝ) (r : SU2) :
    referencePartitionRatio β r=Z (β*(4+2*Thermal.scalar r)) 1/Z (6*β) 1 := by
  simp only [referencePartitionRatio,regionalPartition,incidentWeight_eq,
    ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul]
  have he : β*(4+2*Thermal.scalar (1:SU2))=6*β := by
    simp only [scalar_eq_quaternion_re,quaternion_one,QuaternionAlgebra.re_one]
    ring
  rw [he]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

/-- Restoring this ratio turns a normalized conditional mark back into
its fixed-reference insertion. Both positive normalizers are retained. -/
theorem referencePartitionRatio_mul_expectation (β : ℝ) (r : SU2) (F : C(SU2,ℝ)) :
    referencePartitionRatio β r*expectation volume (conditionalWeight β r) F=
      (∫v : SU2,incidentWeight β r v*F v)/regionalPartition β 1 := by
  rw [conditionalWeight_eq_incident,expectation_smul_density volume _ _ (Real.exp_pos _).ne']
  unfold referencePartitionRatio expectation
  change (regionalPartition β r/regionalPartition β 1)*
    ((∫v : SU2,incidentWeight β r v*F v)/regionalPartition β r)=_
  field_simp [(regionalPartition_pos β r).ne',(regionalPartition_pos β 1).ne']

/-- A nonlinear boundary price from the actual Haar radial normalizer.
The comparison concerns these six incident plaquettes under their
exact original Wilson law. -/
theorem log_referencePartitionRatio_upper {β : ℝ} (hβ : 0≤β) (r : SU2)
    (hr0 : 0≤Thermal.scalar r) :
    Real.log (referencePartitionRatio β r)≤(-2*β+16/3)*potential r := by
  let k:=4+2*Thermal.scalar r
  let a:=k/6
  have hr1:=(Thermal.scalar_bounds r).2
  have ha : (1/2:ℝ)≤a := by dsimp only [a,k];linarith only [hr0]
  have ha1 : a≤1 := by dsimp only [a,k];linarith only [hr1]
  have hscale (x y : ℝ) : radialZ x y=radialZ (x*y) 1 := by
    simp only [radialZ_eq,mul_one]
  have hz : radialZ (6*β) a=Z (β*k) 1 := by
    rw [hscale]
    have he : (6*β)*a=β*k := by dsimp only [a];ring
    rw [he]
    simp only [radialZ,one_smul]
  have hz0 : radialZ (6*β) 1=Z (6*β) 1 := by simp only [radialZ,one_smul]
  have he : Real.log (referencePartitionRatio β r)+2*β*potential r=radialRemainder (6*β) a := by
    rw [referencePartitionRatio_eq,Real.log_div (Z_pos _ _).ne' (Z_pos _ _).ne']
    unfold radialRemainder
    rw [hz,hz0,Thermal.potential_eq]
    dsimp only [a,k]
    ring
  have hb:=radialRemainder_le (s:=6*β) (by positivity) ha ha1
  rw [←he] at hb
  have hcoef : 16*(1-a)=(16/3:ℝ)*potential r := by
    dsimp only [a,k]
    rw [Thermal.potential_eq]
    ring
  rw [hcoef] at hb
  nlinarith only [hb]

theorem referencePartitionRatio_le {β : ℝ} (hβ : 6≤β) (r : SU2)
    (hr0 : 0≤Thermal.scalar r) :
    referencePartitionRatio β r≤Real.exp (-β*potential r) := by
  rw [←Real.exp_log (referencePartitionRatio_pos β r)]
  apply Real.exp_le_exp.mpr
  apply (log_referencePartitionRatio_upper (by linarith only [hβ]) r hr0).trans
  have hp:=(potential_bounds r).1
  have h:=mul_le_mul_of_nonneg_right (show -2*β+16/3≤-β by linarith only [hβ]) hp
  exact h

lemma conditionalWeight_pos (β : ℝ) (r v : SU2) : 0 < conditionalWeight β r v := by
  rw [conditionalWeight_apply]
  exact Real.exp_pos _

attribute [local irreducible] conditionalWeight in
lemma sourceRatio_nonneg (β t : ℝ) (r : SU2) : 0≤sourceRatio β t r := by
  exact expectation_nonneg volume (conditionalWeight β r) (sourceMark β t r) (conditionalWeight_pos β r) (fun v=>(Real.exp_pos _).le)

attribute [local irreducible] conditionalWeight in
lemma badActivity_le_one (β θ : ℝ) (r : SU2) : badActivity β θ r≤1 := by
  have h:=expectation_mono volume (conditionalWeight β r) (cellBadMark θ r) 1
    (conditionalWeight_pos β r) (fun v=>by
      have hg:=(cellGood_bounds θ 0 (updated r v)).1
      change 1-cellGood θ 0 (updated r v)≤1
      linarith only [hg])
  simpa only [badActivity,expectation_one volume _ (conditionalWeight_pos β r)] using h

/-- A source-weighted conditional mark has a finite Haar moment. Its
retained field contribution remains explicit rather than being called entropy. -/
theorem sourceRatio_upper {β t : ℝ} (hβ : 0≤β) (ht : 0≤t) (ht1 : t≤1)
    (r : SU2) (hr0 : 0≤Thermal.scalar r) :
    sourceRatio β t r≤Real.exp (2*t*β*potential r+8*t) := by
  let κ:=β*(4+2*Thermal.scalar r)
  have hκ : 0≤κ := by dsimp only [κ];positivity
  have hrho : Continuous (fun v : SU2 => ((κ, (1:ℍ)), v)) :=
    (continuous_const.prodMk continuous_const).prodMk continuous_id
  have hρ : Continuous (fun v : SU2 => rho κ 1 v) := by
    have h := continuous_rho.comp hrho
    exact h
  have hψ : Continuous (SU2WilsonBlockIntegration.potential : SU2→ℝ) :=
    SU2WilsonBlockIntegration.potential.continuous
  have hm:=kernel_mismatch_exp_moment_le hκ (t:=t/2) (by positivity) (by linarith only [ht1]) (1:ℍ)
  simp only [norm_one,pairing_one,←Thermal.potential_eq] at hm
  have hf (v : SU2) :
      Real.exp (t*β*selectedPotential r v)*rho κ 1 v≤
        Real.exp (2*t*β*potential r)*(Real.exp ((t/2)*κ*potential v)*rho κ 1 v) := by
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (rho_pos κ 1 v).le
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [selectedPotential_eq]
    have hh:=potential_mul_triangle v r⁻¹
    rw [potential_inv] at hh
    have hh':=mul_le_mul_of_nonneg_left hh (mul_nonneg ht hβ)
    have hpos:=mul_nonneg (mul_nonneg (mul_nonneg ht hβ) hr0) (potential_bounds v).1
    dsimp only [κ]
    nlinarith only [hh',hpos]
  rw [sourceRatio,conditional_expectation_eq_kernel]
  change (∫v : SU2,Real.exp (t*β*selectedPotential r v)*rho κ 1 v)≤_
  calc
    _ ≤ ∫v : SU2,Real.exp (2*t*β*potential r)*(Real.exp ((t/2)*κ*potential v)*rho κ 1 v) :=
      integral_mono (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (by fun_prop))
        (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (by fun_prop)) hf
    _ = Real.exp (2*t*β*potential r)*(∫v : SU2,Real.exp ((t/2)*κ*potential v)*rho κ 1 v) :=
      integral_const_mul _ _
    _ ≤ Real.exp (2*t*β*potential r)*Real.exp (16*(t/2)) :=
      mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add];congr 1;ring

/-- The fixed-reference regional normalization pays the boundary-induced
source cost for this actual Wilson region. No generated-law iteration is inferred. -/
theorem reference_source_upper {β t : ℝ} (hβ : 6≤β) (ht : 0≤t) (ht1 : t≤1)
    (r : SU2) (hr0 : 0≤Thermal.scalar r) :
    referencePartitionRatio β r*sourceRatio β t r≤
      Real.exp (8*t-(1-2*t)*β*potential r) := by
  have hb:=referencePartitionRatio_le hβ r hr0
  have hs:=sourceRatio_upper (by linarith only [hβ]) ht ht1 r hr0
  apply (mul_le_mul hb hs (sourceRatio_nonneg β t r) (Real.exp_pos _).le).trans_eq
  rw [←Real.exp_add]
  congr 1
  ring

/-- Keeping the reference-partition interface restores a genuine exponential
price, even though the corresponding normalized bad insertion can be order one. -/
theorem reference_bad_upper {β θ : ℝ} (hβ : 6≤β) (r : SU2) (hr0 : 0≤Thermal.scalar r) :
    referencePartitionRatio β r*badActivity β θ r≤Real.exp (-β*potential r) := by
  apply (mul_le_mul_of_nonneg_left (badActivity_le_one β θ r) (referencePartitionRatio_pos β r).le).trans
  simpa only [mul_one] using referencePartitionRatio_le hβ r hr0

attribute [local irreducible] conditionalWeight in
/-- A physical selected source and the same bad cell retain a paid
fixed-reference price at every source rate through one quarter. -/
theorem reference_source_bad_upper {β θ t : ℝ} (hβ : 6≤β) (ht : 0≤t) (ht1 : t≤1/4)
    (r : SU2) (hr0 : 0≤Thermal.scalar r) :
    referencePartitionRatio β r*expectation volume (conditionalWeight β r)
      (cellBadMark θ r*sourceMark β t r)≤Real.exp (2-β*potential r/2) := by
  have hm : expectation volume (conditionalWeight β r) (cellBadMark θ r*sourceMark β t r)≤
      sourceRatio β t r := by
    apply expectation_mono volume _ _ _ (conditionalWeight_pos β r)
    intro v
    have hg:=(cellGood_bounds θ 0 (updated r v)).1
    have hc : cellBadMark θ r v≤1 := by change 1-cellGood θ 0 (updated r v)≤1;linarith only [hg]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hc
  apply (mul_le_mul_of_nonneg_left hm (referencePartitionRatio_pos β r).le).trans
  apply (reference_source_upper hβ ht (by linarith only [ht1]) r hr0).trans
  apply Real.exp_le_exp.mpr
  have hp:=(potential_bounds r).1
  have hh:=mul_nonneg (show 0≤1/2-2*t by linarith only [ht1])
    (mul_nonneg (show 0≤β by linarith only [hβ]) hp)
  nlinarith only [ht1,hh]

/-- At the boundary family used above the paid insertion has the explicit
thermal birth exponent. This is a value estimate, not a full activity C4 norm. -/
theorem reference_source_bad_thermal {β θ t : ℝ} (hβ : 6≤β) (ht : 0≤t) (ht1 : t≤1/4)
    (r : SU2) (hr0 : 0≤Thermal.scalar r) (hr : ‖quaternion r-1‖=7*θ/8) :
    referencePartitionRatio β r*expectation volume (conditionalWeight β r)
      (cellBadMark θ r*sourceMark β t r)≤Real.exp (2-49*β*θ^2/256) := by
  have h:=reference_source_bad_upper (θ:=θ) hβ ht ht1 r hr0
  have hn:=norm_quaternion_sub_one_sq r
  rw [hr] at hn
  have hp : potential r=49*θ^2/128 := by nlinarith only [hn]
  have he : β*potential r/2=49*β*θ^2/256 := by rw [hp];ring
  simpa only [he] using h


private lemma exists_large_window {p0 : ℝ} (hp0 : 1≤p0) (R B : ℝ) :
    ∃β : ℝ,0<β ∧ B≤β ∧ R≤p0*(1+Real.log β)^2 ∧
      p0*(1+Real.log β)^2≤Real.sqrt β := by
  let u:=max (54*p0) (max R (max B 1))
  have hu54 : 54*p0≤u := le_max_left _ _
  have huR : R≤u := (le_max_left _ _).trans (le_max_right _ _)
  have huB : B≤u := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hu1 : 1≤u := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hu0 : 0≤u := by linarith only [hu1]
  let β:=(Real.exp u)^2
  have hβ : 0<β := sq_pos_of_pos (Real.exp_pos _)
  have hlog : Real.log β=2*u := by simp only [β,Real.log_pow,Real.log_exp,Nat.cast_ofNat]
  have hsqrt : Real.sqrt β=Real.exp u := by
    dsimp only [β]
    rw [Real.sqrt_sq_eq_abs,abs_of_pos (Real.exp_pos _)]
  have he : u≤Real.exp u := by linarith [Real.add_one_le_exp u]
  have hβB : B≤β := by
    have hh:=pow_le_pow_left₀ hu0 he 2
    dsimp only [β]
    nlinarith only [hh,hu1,huB]
  have hpL : u≤p0*(1+2*u)^2 := by
    have hm:=mul_le_mul_of_nonneg_right hp0 (sq_nonneg (1+2*u))
    nlinarith only [hm,hu1,sq_nonneg u]
  have hpU : p0*(1+2*u)^2≤9*p0*u^2 := by
    have hh:=mul_self_le_mul_self (show 0≤1+2*u by linarith only [hu0])
      (show 1+2*u≤3*u by linarith only [hu1])
    have hm:=mul_le_mul_of_nonneg_left hh (show 0≤p0 by linarith only [hp0])
    nlinarith only [hm]
  have hpay : 9*p0*u^2≤u^3/6 := by
    have hm:=mul_le_mul_of_nonneg_right hu54 (sq_nonneg u)
    nlinarith only [hm]
  have he3 : u^3/6≤Real.exp u := by
    have h:=Real.pow_div_factorial_le_exp u hu0 3
    norm_num at h
    exact h
  refine ⟨β,hβ,hβB,?_,?_⟩
  · rw [hlog]
    exact huR.trans hpL
  · rw [hlog,hsqrt]
    exact hpU.trans (hpay.trans he3)

/-- Merely regular exterior fields do not give a uniform conditional bad
price, even at the prescribed logarithmic thermal window. This concerns
one elementary insertion, not every possible connected activity witness. -/
theorem exists_regular_boundary_bad_above_exp (p0 c C B : ℝ) (hp0 : 128≤p0)
    (hc : 0<c) (hC : 0≤C) :
    ∃β : ℝ,∃r : SU2,0<β ∧ B≤β ∧
      let p:=p0*(1+Real.log β)^2
      let θ:=p/Real.sqrt β
      p≤Real.sqrt β ∧
      (∀q : Plaquette 4 volumeIndex,
        ‖quaternion (holonomy (fun i=>background r (linkAt q i)))-1‖≤7*θ/8) ∧
      C*Real.exp (-c*p^2)<badActivity β θ r := by
  let A:=4*(C+1)/c
  have hA : 0≤A := by dsimp only [A];positivity
  let R:=max 64 (Real.sqrt A)
  obtain ⟨β,hβ,hB,hR,hwin⟩:=exists_large_window (show 1≤p0 by linarith only [hp0]) R B
  let p:=p0*(1+Real.log β)^2
  have hp : 64≤p := (le_max_left _ _).trans hR
  have hpA : Real.sqrt A≤p := (le_max_right _ _).trans hR
  have hs:=pow_le_pow_left₀ (Real.sqrt_nonneg A) hpA 2
  rw [Real.sq_sqrt hA] at hs
  have hh : 4*(C+1)≤c*p^2 := by
    have h:=mul_le_mul_of_nonneg_left hs hc.le
    have he : c*A=4*(C+1) := by dsimp only [A];field_simp
    rw [he] at h
    nlinarith only [h]
  have hexp : 4*C<Real.exp (c*p^2) := by linarith [Real.add_one_le_exp (c*p^2)]
  have hprice : C*Real.exp (-c*p^2)<1/4 := by
    rw [show -c*p^2= -(c*p^2) by ring,Real.exp_neg]
    change C/Real.exp (c*p^2)<1/4
    apply (div_lt_iff₀ (Real.exp_pos _)).mpr
    nlinarith only [hexp]
  obtain ⟨r,hreg,hbad,_⟩:=exists_regular_thermal_boundary hβ hp hwin
  exact ⟨β,r,hβ,hB,hwin,hreg,hprice.trans_le hbad⟩

/-- The actual regional Wilson source has no boundary-uniform unshifted
entropy bound on these regular exteriors. The frozen shifted-minimum
comparison and the full, unconditioned source target are different statements. -/
theorem exists_regular_boundary_source_above (p0 t H B : ℝ) (hp0 : 128≤p0)
    (ht : 0<t) :
    ∃β : ℝ,∃r : SU2,0<β ∧ B≤β ∧
      let p:=p0*(1+Real.log β)^2
      let θ:=p/Real.sqrt β
      p≤Real.sqrt β ∧
      (∀q : Plaquette 4 volumeIndex,
        ‖quaternion (holonomy (fun i=>background r (linkAt q i)))-1‖≤7*θ/8) ∧
      H<Real.log (sourceRatio β t r) := by
  let A:=4*(|H|+|Real.log 2|+1)/t
  have hA : 0≤A := by dsimp only [A];positivity
  let R:=max 64 (Real.sqrt A)
  obtain ⟨β,hβ,hB,hR,hwin⟩:=exists_large_window (show 1≤p0 by linarith only [hp0]) R B
  let p:=p0*(1+Real.log β)^2
  have hp : 64≤p := (le_max_left _ _).trans hR
  have hpA : Real.sqrt A≤p := (le_max_right _ _).trans hR
  have hs:=pow_le_pow_left₀ (Real.sqrt_nonneg A) hpA 2
  rw [Real.sq_sqrt hA] at hs
  have hh : 4*(|H|+|Real.log 2|+1)≤t*p^2 := by
    have h:=mul_le_mul_of_nonneg_left hs ht.le
    have he : t*A=4*(|H|+|Real.log 2|+1) := by dsimp only [A];field_simp
    rw [he] at h
    nlinarith only [h]
  have hlower : H<t*p^2/4-Real.log 2 := by
    nlinarith only [hh,le_abs_self H,le_abs_self (Real.log 2)]
  obtain ⟨r,hreg,_,hsource⟩:=exists_regular_thermal_boundary hβ hp hwin
  exact ⟨β,r,hβ,hB,hwin,hreg,hlower.trans_le (hsource t ht.le)⟩

end Mettapedia.QuantumTheory.YangMills.WilsonActivityBoundary
