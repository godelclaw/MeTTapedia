import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSmallFieldHessian

/-!
# Interior curvature and the actual one-step conditional kinetic form

The coordinate-path reconstruction only uses fine plaquettes whose two
plane coordinates are not both odd. These plaquettes are flat at the
canonical lift of every retained field, including curved fields. Keeping
this part of the action separate avoids using a flatness hypothesis for
the positive conditional kinetic comparison.

For alpha>0 put gamma=4/(pi^2*(65536+32/alpha)). The positive
interior-action plus soft-penalty Hessian at the actual lift is at least
gamma times independent rooted counting mass for every retained field.
The full Wilson contact loses at most216*theta times this mass when
retained plaquette chords are at most theta. The actual nonlinear chart
comparison, kernel normalizer and logarithmic Haar Jacobian give

`D2 H >= [beta*(gamma-216theta-2^24*(1+alpha)*r)
           -(2^22+64*exp2)] mass`.

For the width window4<=s/beta<=8, the fixed radius and thermal threshold
are selected before volume and fields. The unchanged calibration
s=4*betaStart is covered whenever betaStart/2<=beta<=betaStart.
All paths, independent variables and normalizers are the implementing
ones. This is a local primitive-Wilson conditional theorem. Preservation
for actual generated interactions, full-law variance and normalized
small/large-field reconstruction remain separate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalKinetic
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge WilsonMaxwellBlock
open SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedPaths SU2WilsonAveragedClassical
open SU2WilsonAveragedKernel SU2WilsonAveragedCurvature
open SU2WilsonAveragedEntropy SU2WilsonAveragedRooted
open SU2WilsonAveragedHessian SU2WilsonAveragedNormalizerHessian
open SU2WilsonAveragedSmallFieldHessian

local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q:=by simpa only [star_trivial] using Quaternion.star_smul r q

def IsInterior {n : ℕ} (p : Plaquette 4 (doubleIndex n)) : Prop :=
  ¬(parity p.1 p.2.1.1=1 ∧ parity p.1 p.2.1.2=1)

def interiorEnergy {E : Type*} [Group E] {n : ℕ} (δ : GroupSeminorm E)
    (U : Link 4 (doubleIndex n)→E) : ℝ :=
  ∑p : Plaquette 4 (doubleIndex n),
    if IsInterior p then δ (holonomy (fun i=>U (linkAt p i)))^2 else 0

lemma interiorEnergy_nonneg {E : Type*} [Group E] {n : ℕ} (δ : GroupSeminorm E)
    (U : Link 4 (doubleIndex n)→E) : 0≤ interiorEnergy δ U := by
  unfold interiorEnergy
  apply sum_nonneg
  intro p _
  split_ifs <;> positivity

lemma interior_reference_flat {E : Type*} [Group E] {n : ℕ}
    (V : Link 4 n→E) (p : Plaquette 4 (doubleIndex n)) (hp : IsInterior p) :
    holonomy (fun i=>referenceLift V (linkAt p i))=1 := by
  rw [holonomy_referenceLift,ite_eq_right hp]

lemma interiorEnergy_reference {E : Type*} [Group E] {n : ℕ} (δ : GroupSeminorm E)
    (V : Link 4 n→E) : interiorEnergy δ (referenceLift V)=0 := by
  unfold interiorEnergy
  apply sum_eq_zero
  intro p _
  split_ifs with hp
  · rw [interior_reference_flat V p hp,map_one_eq_zero];norm_num
  · rfl

lemma sum_cellFace_sq_le {E : Type*} [Group E] {n : ℕ} (δ : GroupSeminorm E)
    (U : Link 4 (doubleIndex n)→E) (v : BlockVertex) (μ ν : Fin 4) (hμν : μ<ν)
    (hμ : (v μ).val<2) (hν : (v ν).val<2) (hint : v μ≠1 ∨ v ν≠1) :
    (∑y : Site 4 n,δ (Cell.face (cellField U y) v μ ν)^2)≤ interiorEnergy δ U := by
  simp_rw [cellField_face U _ v μ ν hμ hν]
  let e : Site 4 n→Plaquette 4 (doubleIndex n) := fun y=>(embed y v,⟨(μ,ν),hμν⟩)
  have hi (y : Site 4 n) : IsInterior (e y) := by
    change ¬(parity (embed y v) μ=1 ∧ parity (embed y v) ν=1)
    rw [parity_embed_eq_one,parity_embed_eq_one]
    tauto
  apply sum_le_sum_of_injOn e
  · intro x _ y _ h
    exact embed_injective v (congrArg Prod.fst h)
  · exact subset_univ _
  · intro y _
    rw [ite_eq_left (hi y)]
    exact le_rfl
  · intro p _ _
    split_ifs <;> positivity

lemma sum_faceTerm_sq_le {E : Type*} [Group E] {n : ℕ} (δ : GroupSeminorm E)
    (U : Link 4 (doubleIndex n)→E) (b : Cell.Corner) (μ ν : Fin 4) (j : Fin 2) :
    (∑y : Site 4 n,δ (Cell.faceTerm (cellField U y) b μ ν j)^2)≤ interiorEnergy δ U := by
  unfold Cell.faceTerm
  split_ifs with hb hμν hj hνμ
  · simpa using interiorEnergy_nonneg δ U
  · apply sum_cellFace_sq_le δ U _ μ ν hμν
      (pathPrefix_lt_two b ν μ) (pathPrefix_lt_two b ν ν)
    right
    simp only [Cell.pathPrefix_apply,lt_self_iff_false,ite_false]
    decide
  · simpa using interiorEnergy_nonneg δ U
  · apply sum_cellFace_sq_le δ U _ ν μ hνμ.1
      (shiftedPrefix_lt_two b ν μ ν j) (shiftedPrefix_lt_two b ν μ μ j)
    left
    simp only [Cell.shiftedPrefix_apply,ne_of_gt hνμ.1,ite_false,
      Cell.pathPrefix_apply,lt_self_iff_false]
    decide
  · simpa using interiorEnergy_nonneg δ U

theorem gaugeFix_relative_interior_le {E : Type*} [Group E] {n : ℕ}
    (δ : GroupSeminorm E) (hc : ∀g U,δ (g*U*g⁻¹)=δ U)
    (U : Link 4 (doubleIndex n)→E) :
    (∑l : Link 4 (doubleIndex n),δ (gaugeFix U l*(referenceLift (blockField U) l)⁻¹)^2)≤
      4096*interiorEnergy δ U := by
  have hcell (b : Cell.Corner) (μ : Fin 4) :
      (∑y : Site 4 n,δ (gaugeFix U (embed y (Cell.corner b),μ)*
        (referenceLift (blockField U) (embed y (Cell.corner b),μ))⁻¹)^2)≤64*interiorEnergy δ U := by
    calc
      _≤∑y : Site 4 n,8*∑ν : Fin 4,∑j : Fin 2,
          δ (Cell.faceTerm (cellField U y) b μ ν j)^2 :=
        sum_le_sum (fun y _=>gaugeFix_relative_sq_le δ hc U y b μ)
      _=8*∑ν : Fin 4,∑j : Fin 2,∑y : Site 4 n,
          δ (Cell.faceTerm (cellField U y) b μ ν j)^2 := by
        rw [←mul_sum,sum_comm]
        congr 1
        apply sum_congr rfl
        intro ν _
        rw [sum_comm]
      _≤8*∑_ν : Fin 4,∑_j : Fin 2,interiorEnergy δ U := by
        gcongr with ν _ j _
        exact sum_faceTerm_sq_le δ U b μ ν j
      _=64*interiorEnergy δ U := by simp;ring
  rw [Fintype.sum_prod_type,←Equiv.sum_comp (siteEquiv n)]
  simp only [Fintype.sum_prod_type,siteEquiv,Equiv.coe_fn_mk]
  rw [sum_comm]
  calc
    _=∑b : Cell.Corner,∑μ : Fin 4,∑y : Site 4 n,
        δ (gaugeFix U (embed y (Cell.corner b),μ)*
        (referenceLift (blockField U) (embed y (Cell.corner b),μ))⁻¹)^2 := by
      apply sum_congr rfl
      intro b _
      rw [sum_comm]
    _≤∑_b : Cell.Corner,∑_μ : Fin 4,64*interiorEnergy δ U := by
      gcongr with b _ μ _
      exact hcell b μ
    _=4096*interiorEnergy δ U := by norm_num [Fintype.card_fun];ring

def interiorAction {n : ℕ} (U : Field (doubleIndex n)) : ℝ :=
  ∑p : Plaquette 4 (doubleIndex n),
    if IsInterior p then potential (holonomy (fun i=>U (linkAt p i))) else 0

lemma interiorAction_nonneg {n : ℕ} (U : Field (doubleIndex n)) : 0≤ interiorAction U := by
  unfold interiorAction
  apply sum_nonneg
  intro p _
  split_ifs
  · exact (potential_bounds _).1
  · exact le_rfl

lemma interiorEnergy_length {n : ℕ} (U : Field (doubleIndex n)) :
    interiorEnergy length U=4*interiorAction U := by
  unfold interiorEnergy interiorAction
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  split_ifs <;> simp only [length_sq_potential,mul_zero]

lemma interiorAction_reference {n : ℕ} (V : Field n) :
    interiorAction (referenceLift V)=0 := by
  have h:=interiorEnergy_reference length V
  rw [interiorEnergy_length] at h
  linarith only [h]

lemma sum_relativeLink_interior_le {n : ℕ} (U : Field (doubleIndex n)) :
    (∑e,relativeLink U e)≤4096*interiorAction U := by
  have h:=gaugeFix_relative_interior_le length length_conjugate U
  simp only [length_sq_potential,←mul_sum,interiorEnergy_length] at h
  unfold relativeLink
  linarith only [h]

lemma sum_paths_potential_interior_le {n : ℕ} (U : Field (doubleIndex n)) :
    (∑l : Link 4 n,∑ε : MaxwellAveragedBlock.Cell 4,
      potential (path U l ε*(blockField U l)⁻¹))≤16384*interiorAction U := by
  have hp:=sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>
    sum_le_sum (fun ε (_ : ε∈(univ : Finset (MaxwellAveragedBlock.Cell 4)))=>
      path_potential_le U l ε))
  simp only [←mul_sum] at hp
  rw [sum_cells_pair] at hp
  have hr:=sum_relativeLink_interior_le U
  linarith only [hp,hr]

lemma sum_meanDefect_interior_le {n : ℕ} (U : Field (doubleIndex n)) :
    (∑l : Link 4 n,meanDefect U l)≤1024*interiorAction U := by
  simp_rw [meanDefect_eq]
  rw [←mul_sum]
  linarith only [sum_paths_potential_interior_le U]

lemma sum_coarsePotential_interior_le {n : ℕ} (U : Field (doubleIndex n)) (V : Field n) :
    (∑l : Link 4 n,potential (blockField U l*(V l)⁻¹))≤
      3072*interiorAction U+2*softPenalty V U := by
  have h:=sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>
    coarsePotential_le_defect_softGap U V l)
  simp only [sum_add_distrib,←mul_sum] at h
  change _≤3072*interiorAction U+2*(∑l : Link 4 n,softGap V U l)
  linarith only [h,sum_meanDefect_interior_le U]

/-- The positive conditional comparison uses only plaquettes flat at the
reference lift, for every retained field and every fine field. -/
theorem rootedDistance_le_interior {n : ℕ} (V : Field n) (U : Field (doubleIndex n)) :
    rootedDistance V U≤65536*interiorAction U+32*softPenalty V U := by
  have hp (e : Link 4 (doubleIndex n)) :
      potential (gaugeFix U e*(referenceLift V e)⁻¹)≤
        2*(relativeLink U e+potential (referenceLift (blockField U) e*(referenceLift V e)⁻¹)) := by
    have h:=seminorm_triangle length (gaugeFix U e) (referenceLift (blockField U) e) (referenceLift V e)
    have hs:=(sq_le_sq₀ (apply_nonneg length _) (by positivity)).mpr h
    have hc:=sq_nonneg (length (gaugeFix U e*(referenceLift (blockField U) e)⁻¹)-
      length (referenceLift (blockField U) e*(referenceLift V e)⁻¹))
    have hab:=length_sq_potential (gaugeFix U e*(referenceLift (blockField U) e)⁻¹)
    have hbc:=length_sq_potential (referenceLift (blockField U) e*(referenceLift V e)⁻¹)
    have hac:=length_sq_potential (gaugeFix U e*(referenceLift V e)⁻¹)
    unfold relativeLink
    nlinarith only [hs,hc,hab,hbc,hac]
  have hs:=sum_le_sum (fun e (_ : e∈(univ : Finset (Link 4 (doubleIndex n))))=>hp e)
  simp only [sum_add_distrib,←mul_sum] at hs
  have he : (fun e : Link 4 (doubleIndex n)=>
      referenceLift (blockField U) e*(referenceLift V e)⁻¹)=referenceLift (blockField U*V⁻¹) := by
    rw [referenceLift_mul,referenceLift_inv]
    rfl
  have hl : (∑e : Link 4 (doubleIndex n),
      potential (referenceLift (blockField U) e*(referenceLift V e)⁻¹))=
      8*∑l : Link 4 n,potential (blockField U l*(V l)⁻¹) := by
    rw [show (fun e : Link 4 (doubleIndex n)=>
        potential (referenceLift (blockField U) e*(referenceLift V e)⁻¹))=
        (fun e=>potential (referenceLift (blockField U*V⁻¹) e)) by rw [←he],
      sum_referenceLift _ _ ((potential_zero_iff 1).mpr rfl)]
    rfl
  rw [hl] at hs
  change rootedDistance V U≤_ at hs
  nlinarith only [hs,sum_relativeLink_interior_le U,
    sum_coarsePotential_interior_le U V,interiorAction_nonneg U]

def positiveAction {n : ℕ} (α : ℝ) (V : Field n) (U : Field (doubleIndex n)) : ℝ :=
  interiorAction U+α*softPenalty V U

lemma positiveAction_nonneg {α : ℝ} (hα : 0≤α) {n : ℕ}
    (V : Field n) (U : Field (doubleIndex n)) : 0≤positiveAction α V U :=
  add_nonneg (interiorAction_nonneg U) (mul_nonneg hα (softPenalty_nonneg V U))

lemma positiveAction_reference {n : ℕ} (α : ℝ) (V : Field n) :
    positiveAction α V (referenceLift V)=0 := by
  rw [positiveAction,interiorAction_reference,softPenalty_referenceLift,mul_zero,add_zero]

theorem rootedDistance_le_positiveAction {α : ℝ} (hα : 0<α) {n : ℕ}
    (V : Field n) (U : Field (doubleIndex n)) :
    rootedDistance V U≤(65536+32/α)*positiveAction α V U := by
  have h:=rootedDistance_le_interior V U
  have h1:=mul_nonneg (div_nonneg (by norm_num : (0:ℝ)≤32) hα.le) (interiorAction_nonneg U)
  have h2:=mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤65536) hα.le) (softPenalty_nonneg V U)
  have he : (65536+32/α)*positiveAction α V U=
      65536*interiorAction U+32*softPenalty V U+
        (32/α)*interiorAction U+65536*α*softPenalty V U := by
    unfold positiveAction
    field_simp
    ring
  rw [he]
  linarith only [h,h1,h2]

lemma contDiff_interiorAction_rootedChart (n : ℕ) (V : Field n) :
    ContDiff ℝ ω (fun A : Tangent n=>interiorAction (rootedChart n V A)) := by
  unfold interiorAction
  apply ContDiff.sum
  intro p _
  split_ifs
  · have hh : ContDiff ℝ ω (fun A : Tangent n=>
        quaternion (holonomy (fun i=>rootedChart n V A (linkAt p i)))) := by
      have h0:=contDiff_quaternion_rootedChart n V (linkAt p 0)
      have h1:=contDiff_quaternion_rootedChart n V (linkAt p 1)
      have h2 : ContDiff ℝ ω (fun A : Tangent n=>
          star (quaternion (rootedChart n V A (linkAt p 2)))) :=
        (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (contDiff_quaternion_rootedChart n V _)
      have h3 : ContDiff ℝ ω (fun A : Tangent n=>
          star (quaternion (rootedChart n V A (linkAt p 3)))) :=
        (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (contDiff_quaternion_rootedChart n V _)
      simpa only [holonomy,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star] using
        ((h0.mul h1).mul h2).mul h3
    simp only [Thermal.potential_eq,scalar_eq_quaternion_re]
    exact contDiff_const.sub (realCLM.contDiff.comp hh)
  · exact contDiff_const

lemma contDiffAt_positiveAction (n : ℕ) (α : ℝ) (V : Field n) :
    ContDiffAt ℝ ω (fun A : Tangent n=>positiveAction α V (rootedChart n V A)) 0 := by
  have hN (l : Link 4 n) : mean (rootedChart n V 0) l≠0 := by
    rw [rootedChart_zero,mean_referenceLift]
    intro hz
    have h:=norm_quaternion (V l)
    rw [hz,norm_zero] at h
    norm_num at h
  have hp (l : Link 4 n) : ContDiffAt ℝ ω (fun A : Tangent n=>softGap V (rootedChart n V A) l) 0 := by
    have hm:=contDiff_mean_rootedChart n V l
    exact (hm.contDiffAt.norm ℝ (hN l)).sub ((contDiff_const.inner ℝ hm).contDiffAt)
  unfold positiveAction softPenalty
  exact (contDiff_interiorAction_rootedChart n V).contDiffAt.add
    (contDiffAt_const.mul (ContDiffAt.sum fun l _=>hp l))

def positiveTangent (n : ℕ) (α : ℝ) (V : Field n) (A : Tangent n) : ℝ :=
  deriv (deriv (fun t : ℝ=>positiveAction α V (rootedChart n V (t • A)))) 0/2

lemma tendsto_positiveTangent {α : ℝ} (hα : 0≤α) (n : ℕ) (V : Field n) (A : Tangent n) :
    Tendsto (fun t : ℝ=>(t^2)⁻¹*positiveAction α V (rootedChart n V (t • A)))
      (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (positiveTangent n α V A)) := by
  have hf : ContDiffAt ℝ 2 (fun A : Tangent n=>positiveAction α V (rootedChart n V A)) 0 :=
    (contDiffAt_positiveAction n α V).of_le (by simp)
  have hg : ContDiffAt ℝ 2 (fun t : ℝ=>t • A) 0 := by fun_prop
  have hf' : ContDiffAt ℝ 2 (fun A : Tangent n=>positiveAction α V (rootedChart n V A))
      ((fun t : ℝ=>t • A) 0) := by simpa only [zero_smul] using hf
  have hc:=hf'.comp 0 hg
  have h0 : positiveAction α V (rootedChart n V ((0:ℝ) • A))=0 := by
    rw [zero_smul,rootedChart_zero,positiveAction_reference]
  have hmin : IsLocalMin (fun t : ℝ=>positiveAction α V (rootedChart n V (t • A))) 0 := by
    filter_upwards [] with t
    rw [h0]
    exact positiveAction_nonneg hα V _
  exact SU2HaarLaplace.tendsto_div_sq_of_contDiffAt hc h0 hmin.deriv_eq_zero

/-- The true positive conditional Hessian has a gap before volume and
every retained field; no flatness or commutativity is assumed. -/
theorem positiveTangent_lower {α : ℝ} (hα : 0<α) (n : ℕ) (V : Field n) (A : Tangent n) :
    (2/(Real.pi^2*(65536+32/α)))*SU2HaarLaplace.coordinateMass A≤positiveTangent n α V A := by
  let C : ℝ:=65536+32/α
  have hC : 0<C := by dsimp only [C];positivity
  have hl : ∀ᶠt : ℝ in 𝓝[Set.Ioi (0:ℝ)] 0,
      (2/(Real.pi^2*C))*SU2HaarLaplace.coordinateMass A≤
        (t^2)⁻¹*positiveAction α V (rootedChart n V (t • A)) := by
    filter_upwards [self_mem_nhdsWithin,
      (SU2HaarLaplace.logDomain_smul_eventually A).filter_mono nhdsWithin_le_nhds] with t ht hdom
    change 0<t at ht
    have he:=SU2HaarLaplace.coordinatePotential_expChart_lower hdom
    rw [SU2HaarLaplace.coordinateMass_smul] at he
    have hd:=rootedDistance_le_positiveAction hα V (rootedChart n V (t • A))
    rw [rootedChart,rootedDistance_rootedSection] at hd
    have h : (2/Real.pi^2)*(t^2*SU2HaarLaplace.coordinateMass A)≤
        C*positiveAction α V (rootedChart n V (t • A)) := he.trans hd
    have hp:=mul_le_mul_of_nonneg_left h
      (div_nonneg (inv_nonneg.mpr (sq_nonneg t)) hC.le)
    have h0 : ((t^2)⁻¹/C)*((2/Real.pi^2)*(t^2*SU2HaarLaplace.coordinateMass A))=
        (2/(Real.pi^2*C))*SU2HaarLaplace.coordinateMass A := by
      field_simp [ne_of_gt ht,ne_of_gt hC,Real.pi_ne_zero]
    have h1 : ((t^2)⁻¹/C)*(C*positiveAction α V (rootedChart n V (t • A)))=
        (t^2)⁻¹*positiveAction α V (rootedChart n V (t • A)) := by
      field_simp [ne_of_gt hC]
    rwa [h0,h1] at hp
  exact ge_of_tendsto (tendsto_positiveTangent hα.le n V A) hl

def boundaryAction {n : ℕ} (U : Field (doubleIndex n)) : ℝ :=
  ∑p : Plaquette 4 (doubleIndex n),
    if IsInterior p then 0 else potential (holonomy (fun i=>U (linkAt p i)))

lemma classicalAction_split {n : ℕ} (α : ℝ) (V : Field n) (U : Field (doubleIndex n)) :
    classicalAction α V U=positiveAction α V U+boundaryAction U := by
  have he : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U=
      interiorAction U+boundaryAction U := by
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply,interiorAction,boundaryAction,←sum_add_distrib]
    apply sum_congr rfl
    intro p _
    split_ifs <;> ring
  rw [classicalAction,positiveAction,he]
  ring

lemma unit_accel_inner {f : ℝ→ℍ} (hf : ContDiff ℝ 2 f) (hunit : ∀t,‖f t‖=1) :
    ⟪f 0,deriv (deriv f) 0⟫_ℝ= -‖deriv f 0‖^2 := by
  have hd (t : ℝ) : HasDerivAt f (deriv f t) t :=
    (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hdd : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
    hf.differentiable_deriv_two.differentiableAt.hasDerivAt
  have horth (t : ℝ) : ⟪f t,deriv f t⟫_ℝ=0 := by
    have h:=(hd t).norm_sq
    have he : (fun x=>‖f x‖^2)=(fun _ : ℝ=>(1:ℝ)) := by simp only [hunit,one_pow]
    rw [he] at h
    have hu:=h.unique (hasDerivAt_const t (1:ℝ))
    linarith only [hu]
  have h:=(hd 0).inner ℝ hdd
  simp only [horth] at h
  have hu:=h.unique (hasDerivAt_const 0 (0:ℝ))
  rw [real_inner_self_eq_norm_sq] at hu
  linarith only [hu]

/-- The negative plaquette contact is proportional to its actual background
chord. No positivity of a nonflat Wilson Hessian is assumed. -/
lemma potential_second_lower {f : ℝ→SU2} {a θ : ℝ}
    (hf : UnitCurveJet (fun t=>quaternion (f t)) 0 a)
    (hθ : ‖quaternion (f 0)-1‖≤θ) :
    -θ*a^2≤deriv (deriv (fun t=>potential (f t))) 0 := by
  have hu:=unit_accel_inner hf.smooth hf.unit
  have hi:=abs_real_inner_le_norm (quaternion (f 0)-1)
    (deriv (deriv (fun t=>quaternion (f t))) 0)
  have hb : |⟪quaternion (f 0)-1,deriv (deriv (fun t=>quaternion (f t))) 0⟫_ℝ|≤θ*a^2 :=
    hi.trans (mul_le_mul hθ hf.acceleration (norm_nonneg _) ((norm_nonneg _).trans hθ))
  rw [inner_sub_left,inner_one,hu] at hb
  simp only [Thermal.potential_eq,scalar_eq_quaternion_re]
  rw [deriv2_oneMinusReal hf.smooth]
  have h:=abs_le.mp hb
  nlinarith only [h.1,sq_nonneg ‖deriv (fun t=>quaternion (f t)) 0‖]

lemma rootedRay_jet (n : ℕ) (V : Field n) (A : Tangent n)
    (e : Link 4 (doubleIndex n)) :
    RelativeUnitCurveJet (fun t=>quaternion (rootedChart n V (t • A) e))
      (fun t=>quaternion (rootedChart n V (t • A) e)) 0
      (rootedAmplitude n (fun i=>3*‖A i‖) e) 0 := by
  have hu (i : RootIndex n) :
      RelativeUnitCurveJet (fun t=>quaternion (expChart (t • A i)))
        (fun t=>quaternion (expChart (t • A i))) 0 (3*‖A i‖) 0 := by
    simpa only [norm_zero,mul_zero,zero_add] using
      (relativeUnitCurveJet_logRay (by simp : ‖(0:Vector)‖≤1) (A i))
  exact relativeUnitCurveJet_rootedSection n V _ _ _ (le_refl 0) hu e

lemma fine_reference_chord {n : ℕ} (V : Field n) {θ : ℝ} (hθ : 0≤θ)
    (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ)
    (p : Plaquette 4 (doubleIndex n)) :
    ‖quaternion (holonomy (fun i=>referenceLift V (linkAt p i)))-1‖≤θ := by
  rw [holonomy_referenceLift]
  split_ifs
  · exact hV _
  · simpa only [quaternion_one,sub_self,norm_zero] using hθ

lemma boundaryAction_second_lower (n : ℕ) (V : Field n) (A : Tangent n) {θ : ℝ} (hθ : 0≤θ)
    (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ) :
    -216*θ*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ=>boundaryAction (rootedChart n V (t • A)))) 0 := by
  let U (t : ℝ):=rootedChart n V (t • A)
  let a:=rootedAmplitude n (fun i=>3*‖A i‖)
  let f (p : Plaquette 4 (doubleIndex n)) (t : ℝ):=
    if IsInterior p then 0 else potential (holonomy (fun i=>U t (linkAt p i)))
  have hJ (p : Plaquette 4 (doubleIndex n)):=
    relativeUnitCurveJet_holonomy U U a (rootedRay_jet n V A) p
  have hf (p : Plaquette 4 (doubleIndex n)) : ContDiffAt ℝ 2 (f p) 0 := by
    dsimp only [f]
    split_ifs
    · exact contDiffAt_const
    · exact (contDiff_potential _ (hJ p).left.smooth).contDiffAt
  have hb (p : Plaquette 4 (doubleIndex n)) :
      -θ*(∑i : Fin 4,a (linkAt p i))^2≤deriv (deriv (f p)) 0 := by
    dsimp only [f]
    split_ifs
    · simp only [deriv_const',deriv_const]
      simpa only [neg_mul] using neg_nonpos.mpr (mul_nonneg hθ (sq_nonneg (∑i : Fin 4,a (linkAt p i))))
    · apply potential_second_lower (hJ p).left
      simpa only [U,zero_smul,rootedChart_zero] using fine_reference_chord V hθ hV p
  have hs:=sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 (doubleIndex n))))=>hb p)
  have ha : (∑p : Plaquette 4 (doubleIndex n),(∑i : Fin 4,a (linkAt p i))^2)≤
      24*MaxwellAveragedGap.mass a := by
    calc
      _≤∑p : Plaquette 4 (doubleIndex n),4*∑i : Fin 4,a (linkAt p i)^2 := by
        apply sum_le_sum
        intro p _
        simpa only [card_univ,Fintype.card_fin,Nat.cast_ofNat] using
          sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i : Fin 4=>a (linkAt p i))
      _=24*MaxwellAveragedGap.mass a := by
        rw [←mul_sum,SU2WilsonAveragedCurvature.sum_linkAt_total (fun e=>a e^2)]
        unfold MaxwellAveragedGap.mass
        ring
  have hm : MaxwellAveragedGap.mass a=9*SU2HaarLaplace.coordinateMass A := by
    rw [rootedAmplitude_mass,SU2HaarLaplace.coordinateMass,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [hm] at ha
  have he : (fun t : ℝ=>boundaryAction (rootedChart n V (t • A)))=(fun t=>∑p,f p t) := rfl
  rw [he,deriv2_sum f hf]
  simp only [←mul_sum] at hs
  have hmul:=mul_le_mul_of_nonneg_left ha hθ
  linarith only [hs,hmul]

lemma contDiff_boundaryAction_rootedChart (n : ℕ) (V : Field n) :
    ContDiff ℝ ω (fun A : Tangent n=>boundaryAction (rootedChart n V A)) := by
  have h:=(contDiff_action_rootedChart n V).sub (contDiff_interiorAction_rootedChart n V)
  convert h using 1
  funext A
  have he:=classicalAction_split 0 V (rootedChart n V A)
  simp only [classicalAction,positiveAction,zero_mul,add_zero] at he
  linarith only [he]

def kineticRate (α : ℝ) : ℝ:=4/(Real.pi^2*(65536+32/α))

lemma kineticRate_pos {α : ℝ} (hα : 0<α) : 0<kineticRate α := by
  unfold kineticRate
  positivity

/-- The full classical Hessian at the actual lift, including the signed
non-Abelian coarse-curvature contact. Constants precede volume and fields. -/
theorem classicalAction_second_lower {α : ℝ} (hα : 0<α) (n : ℕ) (V : Field n)
    (A : Tangent n) {θ : ℝ} (hθ : 0≤θ)
    (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ) :
    (kineticRate α-216*θ)*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ=>chartClassicalAction n α V (t • A))) 0 := by
  have hp : ContDiffAt ℝ 2
      (fun t : ℝ=>positiveAction α V (rootedChart n V (t • A))) 0 := by
    have hh : ContDiffAt ℝ 2 (fun B : Tangent n=>positiveAction α V (rootedChart n V B))
        ((0:ℝ) • A) := by
      simpa only [zero_smul] using (contDiffAt_positiveAction n α V).of_le (by simp)
    have hg : ContDiffAt ℝ 2 (fun t : ℝ=>t • A) 0 := by fun_prop
    exact hh.comp (f := fun t : ℝ => t • A) 0 hg
  have hb : ContDiffAt ℝ 2
      (fun t : ℝ=>boundaryAction (rootedChart n V (t • A))) 0 :=
    (((contDiff_boundaryAction_rootedChart n V).of_le (by simp)).comp
      (contDiff_id.smul contDiff_const)).contDiffAt
  have he : (fun t : ℝ=>chartClassicalAction n α V (t • A))=
      (fun t : ℝ=>positiveAction α V (rootedChart n V (t • A))+
        boundaryAction (rootedChart n V (t • A))) :=
    funext (fun t=>classicalAction_split α V _)
  rw [he,deriv_deriv_add_of_contDiffAt hp hb]
  have hk:=positiveTangent_lower hα n V A
  have hc:=boundaryAction_second_lower n V A hθ hV
  unfold positiveTangent at hk
  have hk2 : kineticRate α*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ=>positiveAction α V (rootedChart n V (t • A)))) 0 := by
    calc
      _=2*((2/(Real.pi^2*(65536+32/α)))*SU2HaarLaplace.coordinateMass A) := by
        unfold kineticRate
        ring
      _≤2*(deriv (deriv (fun t : ℝ=>positiveAction α V (rootedChart n V (t • A)))) 0/2) :=
        mul_le_mul_of_nonneg_left hk (by norm_num)
      _=_ := by ring
  nlinarith only [hk2,hc]

open SU2WilsonAveragedFixedRoot SU2WilsonAveragedHaarHistory

/-- One primitive step with the actual Wilson action, soft kernel,
field-dependent Haar normalizer and logarithmic coordinate Jacobian.
There is no flat-retained-field or depth-dependent threshold. -/
theorem logHamiltonian_second_lower {α β : ℝ} (hα : 0<α) (hβ : 0≤β)
    (n : ℕ) (V : Field n) (B A : Tangent n) {θ r : ℝ}
    (hθ : 0≤θ) (hr : 0≤r) (hrsmall : r≤1/66) (hB : ∀i,‖B i‖≤r)
    (hV : ∀p : Plaquette 4 n,‖quaternion (holonomy (fun i=>V (linkAt p i)))-1‖≤θ) :
    (β*(kineticRate α-216*θ-16777216*(1+α)*r)-(4194304+64*Real.exp 2))*
        SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ=>fixedLogHamiltonian n 0 β α V (B+t • A))) 0 := by
  have hc:=classicalAction_second_lower hα n V A hθ hV
  have hv:=fixedChartAction_hessian_variation hα.le n 0 V B A hr hrsmall hB
  have he:=fixedLogHamiltonian_second_error n 0 (mul_nonneg hα.le hβ) V B A hr hrsmall hB
  change |deriv (deriv (fun t : ℝ=>chartClassicalAction n α V (B+t • A))) 0-
    deriv (deriv (fun t : ℝ=>chartClassicalAction n α V (t • A))) 0|≤_ at hv
  change |deriv (deriv (fun t : ℝ=>fixedLogHamiltonian n 0 β α V (B+t • A))) 0-
    β*deriv (deriv (fun t : ℝ=>chartClassicalAction n α V (B+t • A))) 0|≤_ at he
  have hl:=abs_le.mp hv
  have hH:=abs_le.mp he
  have hm:=mul_le_mul_of_nonneg_left hc hβ
  have hvar:=mul_le_mul_of_nonneg_left hl.1 hβ
  nlinarith only [hm,hvar,hH.1]

def regularRadius (α : ℝ) : ℝ := min (1/66) (kineticRate α/(4*16777216*(1+α)))

lemma regularRadius_pos {α : ℝ} (hα : 0<α) : 0<regularRadius α := by
  unfold regularRadius
  exact lt_min (by norm_num) (div_pos (kineticRate_pos hα) (by positivity))

def thermalThreshold (α p : ℝ) : ℝ :=
  max ((864*p/kineticRate α)^2) (4*(4194304+64*Real.exp 2)/kineticRate α)

/-- A genuine positive Hessian on one fixed rooted chart for every regular
retained field. The thermal curvature cutoff is p/sqrt(beta); alpha,p and
all thresholds precede volume, the background and rotation directions.
This is not a full-law variance or a generated-state preservation theorem. -/
theorem thermal_logHamiltonian_gap {α p β : ℝ} (hα : 0<α) (hp : 0≤p) (hβ : 0<β)
    (hlarge : thermalThreshold α p≤β) (n : ℕ) (V : Field n) (B A : Tangent n)
    (hB : ∀i,‖B i‖≤regularRadius α)
    (hV : ∀q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β) :
    (β*kineticRate α/4)*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ=>fixedLogHamiltonian n 0 β α V (B+t • A))) 0 := by
  have hk:=kineticRate_pos hα
  have hr:=regularRadius_pos hα
  have hrsmall : regularRadius α≤1/66:=min_le_left _ _
  have hrbound : regularRadius α≤kineticRate α/(4*16777216*(1+α)):=min_le_right _ _
  have hR : 16777216*(1+α)*regularRadius α≤kineticRate α/4 := by
    have hh:=(le_div_iff₀ (by positivity : 0<4*16777216*(1+α))).mp hrbound
    nlinarith only [hh]
  have hs:=Real.sqrt_pos.mpr hβ
  have hs2:=Real.sq_sqrt hβ.le
  have hb1 : (864*p/kineticRate α)^2≤β := (le_max_left _ _).trans hlarge
  have hb2 : 4*(4194304+64*Real.exp 2)/kineticRate α≤β := (le_max_right _ _).trans hlarge
  have hroot : 864*p/kineticRate α≤Real.sqrt β := by
    nlinarith only [sq_nonneg (864*p/kineticRate α+Real.sqrt β),hb1,hs2,hs,
      div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤864) hp) hk.le]
  have hcurv : 216*(p/Real.sqrt β)≤kineticRate α/4 := by
    have hh:=(div_le_iff₀ hk).mp hroot
    have hmul : 864*p/Real.sqrt β≤kineticRate α :=
      (div_le_iff₀ hs).mpr (by nlinarith only [hh])
    have he : 864*p/Real.sqrt β=4*(216*(p/Real.sqrt β)) := by ring
    rw [he] at hmul
    linarith only [hmul]
  have hbase : 4194304+64*Real.exp 2≤β*kineticRate α/4 := by
    have hh:=(div_le_iff₀ hk).mp hb2
    nlinarith only [hh]
  have h:=logHamiltonian_second_lower hα hβ.le n V B A (div_nonneg hp hs.le)
    hr.le hrsmall hB hV
  have hm : 0≤SU2HaarLaplace.coordinateMass A := sum_nonneg (fun _ _=>sq_nonneg _)
  have hc : β*kineticRate α/4≤
      β*(kineticRate α-216*(p/Real.sqrt β)-16777216*(1+α)*regularRadius α)-
        (4194304+64*Real.exp 2) := by
    have h1:=mul_le_mul_of_nonneg_left hcurv hβ.le
    have h2:=mul_le_mul_of_nonneg_left hR hβ.le
    nlinarith only [h1,h2,hbase]
  exact (mul_le_mul_of_nonneg_right hc hm).trans h

lemma kineticRate_four_le {α : ℝ} (hα : 4≤α) : kineticRate 4≤kineticRate α := by
  have ha : 0<α := lt_of_lt_of_le (by norm_num) hα
  have hd : 32/α≤(32/4:ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hα
  unfold kineticRate
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith only [hd]) (sq_nonneg Real.pi)

/-- A fixed radius for the implementing window 4 <= s/beta <= 8. -/
def calibratedRadius : ℝ := min (1/66) (kineticRate 4/(36*16777216))

lemma calibratedRadius_pos : 0<calibratedRadius := by
  unfold calibratedRadius
  exact lt_min (by norm_num) (div_pos (kineticRate_pos (by norm_num)) (by norm_num))

lemma calibratedRadius_le {α : ℝ} (ha : 4≤α) (hb : α≤8) :
    calibratedRadius≤regularRadius α := by
  have hα : 0<α := lt_of_lt_of_le (by norm_num) ha
  apply le_min (min_le_left _ _) _
  apply (le_div_iff₀ (by positivity : 0<4*16777216*(1+α))).mpr
  change calibratedRadius*(4*16777216*(1+α))≤kineticRate α
  have hr : calibratedRadius≤kineticRate 4/(36*16777216) := min_le_right _ _
  have hrr:=(le_div_iff₀ (by norm_num : (0:ℝ)<36*16777216)).mp hr
  have hp:=mul_le_mul_of_nonneg_left hb calibratedRadius_pos.le
  have hk:=kineticRate_four_le ha
  nlinarith only [hrr,hp,hk]

lemma thermalThreshold_le_four {α p : ℝ} (ha : 4≤α) (hp : 0≤p) :
    thermalThreshold α p≤thermalThreshold 4 p := by
  have hα : 0<α := lt_of_lt_of_le (by norm_num) ha
  have h4:=kineticRate_pos (by norm_num : (0:ℝ)<4)
  have hk:=kineticRate_four_le ha
  have hq : 864*p/kineticRate α≤864*p/kineticRate 4 :=
    div_le_div_of_nonneg_left (by positivity) h4 hk
  have hs : (864*p/kineticRate α)^2≤(864*p/kineticRate 4)^2 :=
    (sq_le_sq₀ (by positivity [kineticRate_pos hα]) (by positivity)).mpr hq
  unfold thermalThreshold
  exact max_le_max hs (div_le_div_of_nonneg_left (by positivity) h4 hk)

/-- The rate, chart radius and temperature threshold are selected once for
the whole calibrated width window, before any volume or background. -/
theorem calibrated_logHamiltonian_gap {α p β : ℝ} (ha : 4≤α) (hb : α≤8)
    (hp : 0≤p) (hβ : 0<β) (hlarge : thermalThreshold 4 p≤β)
    (n : ℕ) (V : Field n) (B A : Tangent n)
    (hB : ∀i,‖B i‖≤calibratedRadius)
    (hV : ∀q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β) :
    (β*kineticRate 4/4)*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ=>fixedLogHamiltonian n 0 β α V (B+t • A))) 0 := by
  have hα : 0<α := lt_of_lt_of_le (by norm_num) ha
  have h:=thermal_logHamiltonian_gap hα hp hβ
    ((thermalThreshold_le_four ha hp).trans hlarge) n V B A
    (fun i=>(hB i).trans (calibratedRadius_le ha hb)) hV
  have hk:=kineticRate_four_le ha
  have hm : 0≤SU2HaarLaplace.coordinateMass A := sum_nonneg (fun _ _=>sq_nonneg _)
  have hc : β*kineticRate 4/4≤β*kineticRate α/4 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk hβ.le) (by norm_num)
  exact (mul_le_mul_of_nonneg_right hc hm).trans h

/-- The unchanged width s=4*betaStart fits the same constants throughout
the running-coupling window. No trajectory or generated-state entry is
asserted by this parameter specialization. -/
theorem runningWidth_logHamiltonian_gap {βstart β p : ℝ}
    (hβ : 0<β) (hlo : βstart/2≤β) (hhi : β≤βstart)
    (hp : 0≤p) (hlarge : thermalThreshold 4 p≤β)
    (n : ℕ) (V : Field n) (B A : Tangent n)
    (hB : ∀i,‖B i‖≤calibratedRadius)
    (hV : ∀q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β) :
    (β*kineticRate 4/4)*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ=>fixedLogHamiltonian n 0 β (4*βstart/β) V (B+t • A))) 0 := by
  apply calibrated_logHamiltonian_gap _ _ hp hβ hlarge n V B A hB hV
  · apply (le_div_iff₀ hβ).mpr
    nlinarith only [hhi]
  · apply (div_le_iff₀ hβ).mpr
    nlinarith only [hlo]

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalKinetic
