/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedThermalResponse
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRegional
import Mettapedia.QuantumTheory.YangMills.WilsonKineticResponse
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingEnergy

/-!
# Regional Haar normalization for the averaged Wilson kernel

At fixed calibration `4 beta <= s <= 8 beta`, the exact normalized kernel
cost is trapped between two multiples of the rooted coordinate potential.
The upper comparison uses a flat retained field, including nontrivial flat
holonomy. No lower bound on the path-mean norm or global chart is imposed.

Write `a = wilsonReserve/65544`, `b = 512*referenceUpper+2`, and
`h = 8*log(4*b/a)`. These positive constants precede volume, reference depth,
retained fields, regions and sources. For a chosen finite coordinate set S,
keep its exterior at the reference values and integrate its full Haar space.
If `lambda S_W <= E <= referenceUpper S_W`, `0 <= F <= E`, `t <= 1/2`, and
`0 <= B <= 1` vanishes below coordinate potential delta, then

  integral exp(t*beta*F) * B * W / integral W
    <= exp(h*card(S) - beta*a*delta/4).

The denominator is the same coupled reference integral without the source
or cutoff. Product partition functions are comparison bounds, not a changed
reference measure. The finite-parameter Haar ratio cancels the thermal scales.

The complete integer-path kinetic reference, including all winding terms,
satisfies the energy hypotheses at every reference depth. Full-coordinate
specializations also cover the actual Wilson starting action and the finite
short-connector reference. Exact rooted Haar reduction identifies their
full-field conditional integrals, and the constant vacuum factor cancels.

Entropy counts every integrated coordinate, not merely selected source
anchors or bad seeds. General regular exteriors, actual generated-prior
comparison, connected interfaces and fourth responses remain separate
obligations. This estimate does not prove the signed curvature reserve.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512
open MeasureTheory Finset Set
open scoped Classical Quaternion Topology InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonRegionalNormalization
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAveragedKernel SU2WilsonAveragedHessian SU2WilsonAveragedClassical
open SU2WilsonAveragedPaths SU2WilsonAveragedRooted SU2WilsonAveragedEntropy
open SU2WilsonAveragedBlock SU2WilsonAveragedThermalResponse

lemma logZ_norm_le {s : ℝ} (hs : 0≤s) {q : ℍ} (hq : ‖q‖≤1) :
    Real.log (Z s q)≤Real.log (Z s 1) := by
  have hm : MonotoneOn (fun r : ℝ=>Real.log (radialZ s r)) (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun r _=>(hasDerivAt_log_radialZ s r).continuousAt.continuousWithinAt)
      (fun r _=>(hasDerivAt_log_radialZ s r).differentiableAt.differentiableWithinAt)
      (fun r hr=>by
        rw [(hasDerivAt_log_radialZ s r).deriv]
        have hr' : r∈Ioo (0:ℝ) 1 := by simpa only [interior_Icc] using hr
        exact mul_nonneg hs (radialMean_nonneg hs hr'.1.le))
  have h:=hm ⟨norm_nonneg _,hq⟩ ⟨zero_le_one,le_rfl⟩ hq
  simpa only [radialZ,one_smul,←Z_eq_radial] using h

lemma relativeCost_upper_linear {s : ℝ} (hs : 0≤s) {q : ℍ} (hq : ‖q‖≤1) (v : SU2) :
    relativeKernelCost s q v≤s*(1-pairing v q) := by
  have h:=logZ_norm_le hs hq
  unfold relativeKernelCost rho
  rw [Real.log_div (ne_of_gt (weight_pos _ _ _)) (ne_of_gt (Z_pos _ _)),
    Real.log_div (ne_of_gt (weight_pos _ _ _)) (ne_of_gt (Z_pos _ _))]
  simp only [weight,ContinuousMap.coe_mk,Real.log_exp]
  have hp : pairing (1:SU2) (1:ℍ)=1 := by simp [pairing,quaternion_one ]
  rw [hp]
  linarith only [h]

lemma sum_path_defect_le {n : ℕ} (V : Field n) (U : Field (doubleIndex n)) :
    (∑l : Link 4 n,(1-pairing (V l) (mean U l)))≤rootedDistance V U/4 := by
  let f (e : Link 4 (doubleIndex n)):=potential (gaugeFix U e*(referenceLift V e)⁻¹)
  have hp (l : Link 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
      potential (path U l ε*(V l)⁻¹)≤2*(f (MaxwellAveragedBlock.cellPoint l.1 ε,l.2)+
        f (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2)) := by
    rw [path_eq_gaugeFix_pair,←referenceLift_pair V l.1 ε l.2]
    exact potential_product_pair_le _ _ _ _
  have he (l : Link 4 n) :
      1-pairing (V l) (mean U l)=
        (1/16:ℝ)*∑ε : MaxwellAveragedBlock.Cell 4,potential (path U l ε*(V l)⁻¹) := by
    have hh : pairing (V l) (mean U l)=
        (1/16:ℝ)*∑ε : MaxwellAveragedBlock.Cell 4,(1-potential (path U l ε*(V l)⁻¹)) := by
      simp only [mean,pairing,inner_smul_right,inner_sum]
      change (1/16:ℝ)*(∑ε : MaxwellAveragedBlock.Cell 4,pairing (V l) (quaternion (path U l ε)))=_
      simp only [pairing_quaternion]
    rw [hh]
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat]
    ring
  have hpath:=sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>
    sum_le_sum (fun ε (_ : ε∈(univ : Finset (MaxwellAveragedBlock.Cell 4)))=>hp l ε))
  simp only [←mul_sum] at hpath
  rw [sum_cells_pair] at hpath
  change _≤2*(2*rootedDistance V U) at hpath
  simp_rw [he]
  rw [←mul_sum]
  linarith only [hpath]

lemma kernelCost_sum_upper {s : ℝ} (hs : 0≤s) {n : ℕ}
    (V : Field n) (U : Field (doubleIndex n)) :
    (∑l : Link 4 n,relativeKernelCost s (mean U l) (V l))≤s/4*rootedDistance V U := by
  have h:=sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>
    relativeCost_upper_linear hs (norm_mean_le U l) (V l))
  rw [←mul_sum] at h
  have h':=mul_le_mul_of_nonneg_left (sum_path_defect_le V U) hs
  exact h.trans (by nlinarith only [h'])


open WilsonKineticReference WilsonKineticResponse

def lowerRate : ℝ := wilsonReserve/65544
def referenceUpper : ℝ := energyUpper+WilsonKineticWinding.integerEnergyUpper+1
lemma referenceUpper_pos : 0<referenceUpper := by
  unfold referenceUpper
  positivity [energyUpper_pos,WilsonKineticWinding.integerEnergyUpper_pos]
lemma referenceUpper_ge_one : 1≤referenceUpper := by
  unfold referenceUpper
  linarith only [energyUpper_pos,WilsonKineticWinding.integerEnergyUpper_pos]
def upperRate : ℝ := 512*referenceUpper+2
lemma lowerRate_pos : 0<lowerRate := div_pos wilsonReserve_pos (by norm_num)
lemma lowerRate_le_one : lowerRate≤1 := by norm_num [lowerRate,wilsonReserve]
lemma upperRate_ge_two : 2≤upperRate := by
  unfold upperRate
  have h:=referenceUpper_pos
  linarith
lemma upperRate_pos : 0<upperRate := lt_of_lt_of_le (by norm_num) upperRate_ge_two

def cost {n : ℕ} (β s : ℝ) (E : C(Field (doubleIndex n),ℝ))
    (V : Field n) (u : RootConfig n) : ℝ :=
  β*E (rootedSection n V u)+∑l : Link 4 n,
    relativeKernelCost s (mean (rootedSection n V u) l) (V l)

private lemma continuous_relativeKernel {n : ℕ} (s : ℝ) (V : Field n) (l : Link 4 n) :
    Continuous (fun U : Field (doubleIndex n) => relativeKernelCost s (mean U l) (V l)) := by
  have hp : Continuous (fun U : Field (doubleIndex n) => ((s, mean U l), V l)) :=
    (continuous_const.prodMk (continuous_mean l)).prodMk continuous_const
  have hc := continuous_rho.comp hp
  exact (hc.log (fun U => (rho_pos _ _ _).ne')).neg.add continuous_const

@[fun_prop] lemma continuous_cost {n : ℕ} (β s : ℝ) (E : C(Field (doubleIndex n),ℝ))
    (V : Field n) : Continuous (cost β s E V) := by
  have hg := continuous_rootedSection n V
  have he : Continuous (fun u => β * E (rootedSection n V u)) :=
    continuous_const.mul (E.continuous.comp hg)
  have hsum : Continuous (fun u => ∑ l : Link 4 n,
      relativeKernelCost s (mean (rootedSection n V u) l) (V l)) := by
    apply continuous_finsetSum
    intro l _
    exact (continuous_relativeKernel s V l).comp hg
  exact he.add hsum

lemma cost_lower {n : ℕ} {β s : ℝ} (hβ : 0≤β) (hs : 4*β≤s)
    (E : C(Field (doubleIndex n),ℝ))
    (hE : ∀U,wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤E U)
    (V : Field n) (u : RootConfig n) :
    β*lowerRate*SU2HaarLaplace.coordinatePotential u≤cost β s E V u := by
  let U:=rootedSection n V u
  have hP:=softPenalty_nonneg V U
  have hS:=SU2WilsonAssembly.ScaleTwo.totalAction_nonneg (doubleIndex n) U
  have hk:=sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>
    relativeKernelCost_ge (show 0≤s by linarith) (norm_mean_le U l) (V l))
  simp only [←mul_sum] at hk
  change s*softPenalty V U≤_ at hk
  have he:=mul_le_mul_of_nonneg_left (hE U) hβ
  have hd:=rootedDistance_le_action (by norm_num : (0:ℝ)<4) V U
  norm_num only [show (32:ℝ)/4=8 by norm_num,show (65536:ℝ)+8=65544 by norm_num] at hd
  have hd':=mul_le_mul_of_nonneg_left hd (mul_nonneg hβ wilsonReserve_pos.le)
  have hw : wilsonReserve≤1 := by norm_num [wilsonReserve]
  have hs' : 4*(β*wilsonReserve)≤s := (by nlinarith only [hs,mul_nonneg hβ (sub_nonneg.mpr hw)])
  have hm:=mul_le_mul_of_nonneg_right hs' hP
  rw [rootedDistance_rootedSection] at hd'
  change β*lowerRate*(∑i,potential (u i))≤_
  dsimp only [cost,U,lowerRate] at *
  unfold classicalAction at hd'
  nlinarith only [he,hk,hd',hm]

lemma cost_upper_flat {n : ℕ} {β s : ℝ} (hβ : 0≤β) (hs0 : 0≤s) (hs : s≤8*β)
    (E : C(Field (doubleIndex n),ℝ))
    (hE : ∀U,E U≤referenceUpper*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) (u : RootConfig n) :
    cost β s E V u≤β*upperRate*SU2HaarLaplace.coordinatePotential u := by
  let U:=rootedSection n V u
  have hS:=action_le_rootedDistance V U
  rw [hV,mul_zero,add_zero] at hS
  have he:=(hE U).trans (mul_le_mul_of_nonneg_left hS (referenceUpper_pos.le))
  have he':=mul_le_mul_of_nonneg_left he hβ
  have hk:=kernelCost_sum_upper hs0 V U
  have hd : 0≤rootedDistance V U := sum_nonneg (fun _ _=>(potential_bounds _).1)
  have hm:=mul_le_mul_of_nonneg_right hs hd
  dsimp only [U] at he' hk hd hm
  rw [rootedDistance_rootedSection] at he' hk hd hm
  change _≤β*upperRate*(∑i,potential (u i))
  unfold cost upperRate
  nlinarith only [he',hk,hm]


abbrev mass {ι : Type*} [Fintype ι] (u : ι→SU2) : ℝ := SU2HaarLaplace.coordinatePotential u

lemma mass_nonneg {ι : Type*} [Fintype ι] (u : ι→SU2) : 0≤mass u :=
  sum_nonneg (fun _ _=>(potential_bounds _).1)

def patch {n : ℕ} (S : Finset (RootIndex n)) (u : S→SU2) : RootConfig n :=
  @Function.updateFinset (RootIndex n) (fun _=>SU2) (fun a b=>Classical.propDecidable (a=b)) 1 S u

@[fun_prop] lemma continuous_patch {n : ℕ} (S : Finset (RootIndex n)) : Continuous (patch S) := by
  apply continuous_pi
  intro i
  by_cases hi : i∈S
  · simpa only [patch, Function.updateFinset, dite_eq_left hi] using
      (continuous_apply (⟨i,hi⟩ : S))
  · simpa only [patch, Function.updateFinset, dite_eq_right hi] using
      (continuous_const : Continuous (fun _ : S→SU2 => (1 : RootConfig n) i))

lemma mass_patch {n : ℕ} (S : Finset (RootIndex n)) (u : S→SU2) : mass (patch S u)=mass u := by
  classical
  let f : RootIndex n→ℝ := fun i=>potential (patch S u i)
  have h : (∑i:S, f i)+(∑i : {i // i∉S}, f i)=∑i,f i := by
    rw [sum_coe_sort S f, ←sum_subtype (p:=fun i=>i∉S) Sᶜ (fun i=>Finset.mem_compl) f]
    exact sum_add_sum_compl S f
  change (∑i,f i)=∑i:S,potential (u i)
  rw [←h]
  have h₁ : (∑i:S,f i)=∑i:S,potential (u i) := by
    apply sum_congr rfl
    intro i _
    simp only [f,patch,Function.updateFinset,dite_eq_left i.property]
  have h₂ : (∑i : {i // i∉S},f i)=0 := by
    apply sum_eq_zero
    intro i _
    simp only [f,patch,Function.updateFinset,dite_eq_right i.property,Pi.one_apply,
      SU2WilsonAssembly.Periodic.potential_one]
  rw [h₁,h₂,add_zero]

def regionWeight {n : ℕ} (β s : ℝ) (E : C(Field (doubleIndex n),ℝ))
    (V : Field n) (S : Finset (RootIndex n)) : C(S→SU2,ℝ) :=
  ⟨fun u=>Real.exp (-cost β s E V (patch S u)),by fun_prop⟩

def regionPartition {n : ℕ} (β s : ℝ) (E : C(Field (doubleIndex n),ℝ))
    (V : Field n) (S : Finset (RootIndex n)) : ℝ := ∫u,regionWeight β s E V S u

lemma regionPartition_pos {n : ℕ} (β s : ℝ) (E : C(Field (doubleIndex n),ℝ))
    (V : Field n) (S : Finset (RootIndex n)) : 0<regionPartition β s E V S :=
  WilsonBlockElimination.partition_pos volume _ (fun _=>Real.exp_pos _)

private lemma ci {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {f : X→ℝ} (hf : Continuous f) :
    Integrable f μ := CompactTransferGap.IntegralKernel.integrable_continuous_fun μ hf

lemma regionPartition_lower {n : ℕ} {β s : ℝ} (hβ : 0≤β) (hs0 : 0≤s) (hs : s≤8*β)
    (E : C(Field (doubleIndex n),ℝ))
    (hE : ∀U,E U≤referenceUpper*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (S : Finset (RootIndex n)) :
    Thermal.laplace (β*upperRate)^S.card≤regionPartition β s E V S := by
  rw [show Thermal.laplace (β*upperRate)^S.card=
    ∫u : S→SU2,Real.exp (-(β*upperRate)*mass u) by
      rw [SU2WilsonAveragedRegional.integral_exp_coordinatePotential,Fintype.card_coe]]
  apply integral_mono (ci volume (by dsimp only [mass];unfold SU2HaarLaplace.coordinatePotential;fun_prop))
    (ci volume (regionWeight β s E V S).continuous)
  intro u
  change Real.exp _≤Real.exp _
  apply Real.exp_le_exp.mpr
  have h:=cost_upper_flat hβ hs0 hs E hE V hV (patch S u)
  change cost β s E V (patch S u)≤β*upperRate*mass (patch S u) at h
  rw [mass_patch] at h
  linarith only [h]

lemma sourced_cost_lower {n : ℕ} {β s t : ℝ} (hβ : 0≤β) (hs : 4*β≤s) (ht : t≤1/2)
    (E : C(Field (doubleIndex n),ℝ))
    (hE : ∀U,wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤E U)
    (V : Field n) (u : RootConfig n) (F : ℝ) (hF : 0≤F)
    (hFE : F≤E (rootedSection n V u)) :
    β*lowerRate/2*mass u≤cost β s E V u-t*β*F := by
  have h:=cost_lower (β:=β/2) (s:=s) (by positivity) (by linarith only [hs,hβ]) E hE V u
  have htF:=mul_le_mul_of_nonneg_right ht hF
  have hm:=mul_le_mul_of_nonneg_left (show t*F≤E (rootedSection n V u)/2 by linarith only [htF,hFE]) hβ
  unfold cost at *
  nlinarith only [h,hm]

def entropyPerCoordinate : ℝ := 8*Real.log (4*upperRate/lowerRate)

lemma entropyPerCoordinate_pos : 0<entropyPerCoordinate := by
  have hratio : 1<4*upperRate/lowerRate := by
    apply (lt_div_iff₀ lowerRate_pos).mpr
    have h:=upperRate_ge_two
    have hl:=lowerRate_le_one
    linarith only [h,hl]
  unfold entropyPerCoordinate
  exact mul_pos (by norm_num) (Real.log_pos hratio)

lemma laplace_ratio {β : ℝ} (hβ : 0<β) :
    Thermal.laplace (β*lowerRate/4)≤
      Real.exp entropyPerCoordinate*Thermal.laplace (β*upperRate) := by
  have ha : 0<β*lowerRate/4 := div_pos (mul_pos hβ lowerRate_pos) (by norm_num)
  have hab : β*lowerRate/4≤β*upperRate := by
    have hc : lowerRate/4≤upperRate := by linarith [lowerRate_le_one,upperRate_ge_two]
    nlinarith only [mul_le_mul_of_nonneg_left hc hβ.le]
  have h:=Thermal.laplace_le_ratio_pow_mul ha hab
  have hr : β*upperRate/(β*lowerRate/4)=4*upperRate/lowerRate := by field_simp
  rw [hr] at h
  have he : Real.exp entropyPerCoordinate=(4*upperRate/lowerRate)^8 := by
    rw [entropyPerCoordinate,show (8:ℝ)=((8:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log (div_pos (mul_pos (by norm_num) upperRate_pos) lowerRate_pos)]
  rwa [he]

/-- A full-Haar insertion on an arbitrary finite set of independent rooted coordinates.
The exterior coordinates equal their reference values; the exact kernel stays inside. -/
theorem regional_bad_source {n : ℕ} {β s t δ : ℝ} (hβ : 0<β)
    (hs : 4*β≤s) (hs8 : s≤8*β) (ht : t≤1/2)
    (E : C(Field (doubleIndex n),ℝ))
    (hElo : ∀U,wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤E U)
    (hEhi : ∀U,E U≤referenceUpper*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (S : Finset (RootIndex n)) (F B : C(S→SU2,ℝ))
    (hF : ∀u,0≤F u ∧ F u≤E (rootedSection n V (patch S u)))
    (hB : ∀u,0≤B u ∧ B u≤1) (hzero : ∀u,mass u<δ→B u=0) :
    (∫u,Real.exp (t*β*F u)*B u*regionWeight β s E V S u)/regionPartition β s E V S≤
      Real.exp (entropyPerCoordinate*S.card-β*lowerRate*δ/4) := by
  let A:ℝ:= -β*lowerRate*δ/4
  have hp (u : S→SU2) :
      Real.exp (t*β*F u)*B u*regionWeight β s E V S u≤
        Real.exp A*Real.exp (-(β*lowerRate/4)*mass u) := by
    by_cases hu : δ≤mass u
    · have hm:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hB u).2 (Real.exp_pos (t*β*F u)).le)
        (show 0≤regionWeight β s E V S u from (Real.exp_pos _).le)
      simp only [mul_one] at hm
      apply hm.trans
      change Real.exp _*Real.exp _≤_
      rw [←Real.exp_add,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hc:=sourced_cost_lower hβ.le hs ht E hElo V (patch S u) (F u) (hF u).1 (hF u).2
      rw [mass_patch] at hc
      have hd:=mul_le_mul_of_nonneg_left hu (show 0≤β*lowerRate from mul_nonneg hβ.le lowerRate_pos.le)
      dsimp only [A]
      nlinarith only [hc,hd]
    · rw [hzero u (lt_of_not_ge hu),mul_zero,zero_mul]
      positivity
  have hn : (∫u,Real.exp (t*β*F u)*B u*regionWeight β s E V S u)≤
      Real.exp A*Thermal.laplace (β*lowerRate/4)^S.card := by
    rw [show Thermal.laplace (β*lowerRate/4)^S.card=
      ∫u : S→SU2,Real.exp (-(β*lowerRate/4)*mass u) by
        rw [SU2WilsonAveragedRegional.integral_exp_coordinatePotential,Fintype.card_coe],
      ←integral_const_mul]
    exact integral_mono (ci volume (by fun_prop))
      (ci volume (by dsimp only [mass];unfold SU2HaarLaplace.coordinatePotential;fun_prop)) hp
  have hpow:=pow_le_pow_left₀ (Thermal.laplace_pos _).le (laplace_ratio hβ) S.card
  rw [mul_pow,←Real.exp_nat_mul] at hpow
  have he : Real.exp A*Real.exp ((S.card:ℝ)*entropyPerCoordinate)=
      Real.exp (entropyPerCoordinate*S.card-β*lowerRate*δ/4) := by
    rw [←Real.exp_add]
    congr 1
    dsimp only [A]
    ring
  apply (div_le_iff₀ (regionPartition_pos β s E V S)).mpr
  calc
    _≤Real.exp A*Thermal.laplace (β*lowerRate/4)^S.card:=hn
    _≤Real.exp A*(Real.exp ((S.card:ℝ)*entropyPerCoordinate)*Thermal.laplace (β*upperRate)^S.card):=
      mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _=Real.exp (entropyPerCoordinate*S.card-β*lowerRate*δ/4)*Thermal.laplace (β*upperRate)^S.card:=by rw [←mul_assoc,he]
    _≤_:=mul_le_mul_of_nonneg_left
      (regionPartition_lower hβ.le (by linarith only [hs,hβ]) hs8 E hEhi V hV S) (Real.exp_pos _).le

lemma integral_patch_univ {n : ℕ} (f : RootConfig n→ℝ) :
    (∫u : ↥(univ : Finset (RootIndex n))→SU2,f (patch univ u))=∫u,f u := by
  let e : ↥(univ : Finset (RootIndex n))≃RootIndex n :=
    {toFun:=Subtype.val,invFun:=fun i=>⟨i,mem_univ i⟩,
      left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
  have h:= (volume_measurePreserving_piCongrLeft (fun _ : RootIndex n=>SU2) e).integral_comp' f
  convert h using 1
  apply integral_congr_ae
  filter_upwards [] with u
  congr 1
  funext i
  simp only [patch,Function.updateFinset,
    MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply,e,Equiv.coe_fn_symm_mk]
  rw [dite_eq_left (Finset.mem_univ i)]

/-- All independent coordinates may be integrated. Entropy is extensive in their
number; this statement does not charge only the selected source anchors. -/
theorem rooted_source {n : ℕ} {β s t : ℝ} (hβ : 0<β)
    (hs : 4*β≤s) (hs8 : s≤8*β) (ht : t≤1/2)
    (E : C(Field (doubleIndex n),ℝ))
    (hElo : ∀U,wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤E U)
    (hEhi : ∀U,E U≤referenceUpper*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (F : C(RootConfig n,ℝ)) (hF : ∀u,0≤F u ∧ F u≤E (rootedSection n V u)) :
    (∫u,Real.exp (t*β*F u)*Real.exp (-cost β s E V u))/(∫u,Real.exp (-cost β s E V u))≤
      Real.exp (entropyPerCoordinate*Fintype.card (RootIndex n)) := by
  let F' : C(↥(univ : Finset (RootIndex n))→SU2,ℝ):=⟨fun u=>F (patch univ u),by fun_prop⟩
  have h:=regional_bad_source (δ:=0) hβ hs hs8 ht E hElo hEhi V hV univ F' 1
    (fun u=>hF (patch univ u)) (fun _=>⟨zero_le_one,le_rfl⟩)
    (fun u hu=>False.elim (not_lt_of_ge (mass_nonneg u) hu))
  rw [←integral_patch_univ (fun u=>Real.exp (t*β*F u)*Real.exp (-cost β s E V u)),
    ←integral_patch_univ (fun u=>Real.exp (-cost β s E V u))]
  simpa only [F',ContinuousMap.coe_mk,ContinuousMap.one_apply,mul_one,regionPartition,regionWeight,
    Finset.card_univ,mul_zero,zero_div,sub_zero] using h

def completedReference {n : ℕ} (j : ℕ) : C(Field n,ℝ) :=
  ⟨WilsonKineticWinding.integerEnergy j univ,WilsonKineticWinding.continuous_integerEnergy j univ⟩
def shortReference {n : ℕ} (j : ℕ) : C(Field n,ℝ) :=
  ⟨WilsonKineticReference.energy j univ,WilsonKineticReference.continuous_energy j univ⟩

lemma completedReference_bounds {n : ℕ} (j : ℕ) (U : Field n) :
    wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction n U≤completedReference j U ∧
    completedReference j U≤referenceUpper*SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  refine ⟨WilsonKineticWinding.integerEnergy_lower j U,?_⟩
  exact (WilsonKineticWinding.integerEnergy_upper j U).trans
    (mul_le_mul_of_nonneg_right (by unfold referenceUpper;linarith only [energyUpper_pos])
      (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg n U))

lemma shortReference_bounds {n : ℕ} (j : ℕ) (U : Field n) :
    wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction n U≤shortReference j U ∧
    shortReference j U≤referenceUpper*SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  constructor
  · simpa only [shortReference,ContinuousMap.coe_mk,SU2WilsonAssembly.ScaleTwo.totalAction_apply] using energy_lower j univ U
  · exact (energy_upper n j U).trans
      (mul_le_mul_of_nonneg_right (by unfold referenceUpper;linarith only [WilsonKineticWinding.integerEnergyUpper_pos])
        (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg n U))

lemma wilson_bounds {n : ℕ} (U : Field n) :
    wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction n U≤SU2WilsonAssembly.ScaleTwo.totalAction n U ∧
    SU2WilsonAssembly.ScaleTwo.totalAction n U≤referenceUpper*SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  have h:=SU2WilsonAssembly.ScaleTwo.totalAction_nonneg n U
  exact ⟨mul_le_of_le_one_left h (by norm_num [wilsonReserve]),le_mul_of_one_le_left h referenceUpper_ge_one⟩

/-- Uniform finite thermal entropy for the full integer-path kinetic reference,
including its winding interaction. -/
theorem completed_regional_bad_source {n : ℕ} (j : ℕ) {β s t δ : ℝ} (hβ : 0<β)
    (hs : 4*β≤s) (hs8 : s≤8*β) (ht : t≤1/2)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (S : Finset (RootIndex n)) (T : Finset (Plaquette 4 (doubleIndex n))) (B : C(S→SU2,ℝ))
    (hB : ∀u,0≤B u ∧ B u≤1) (hzero : ∀u,mass u<δ→B u=0) :
    (∫u,Real.exp (t*β*WilsonKineticWinding.integerEnergy j T (rootedSection n V (patch S u)))*
      B u*regionWeight β s (completedReference j) V S u)/regionPartition β s (completedReference j) V S≤
      Real.exp (entropyPerCoordinate*S.card-β*lowerRate*δ/4) := by
  let F : C(S→SU2,ℝ):=⟨fun u=>WilsonKineticWinding.integerEnergy j T (rootedSection n V (patch S u)),by fun_prop⟩
  exact regional_bad_source hβ hs hs8 ht (completedReference j)
    (fun U=>(completedReference_bounds j U).1) (fun U=>(completedReference_bounds j U).2)
    V hV S F B (fun u=>⟨WilsonKineticWinding.integerEnergy_nonneg j T _,
      WilsonKineticWinding.integerEnergy_mono j (subset_univ T) _⟩) hB hzero

/-- The aligned vacuum factor is independent of the field and cancels in
normalized expectations; each implementing kernel normalizer remains. -/
def fieldWeight {n : ℕ} (β s : ℝ) (E : C(Field (doubleIndex n),ℝ)) (V : Field n) :
    C(Field (doubleIndex n),ℝ) :=
  ⟨fun U=>Real.exp (-(β*E U+∑l : Link 4 n,relativeKernelCost s (mean U l) (V l))),by
    have he : Continuous (fun U => β * E U) := continuous_const.mul E.continuous
    have hsum : Continuous (fun U : Field (doubleIndex n) => ∑ l : Link 4 n,
        relativeKernelCost s (mean U l) (V l)) := by
      apply continuous_finsetSum
      intro l _
      exact continuous_relativeKernel s V l
    exact (he.add hsum).neg.rexp⟩

lemma fieldWeight_eq_kernel {n : ℕ} (β s : ℝ) (E : C(Field (doubleIndex n),ℝ))
    (V : Field n) (U : Field (doubleIndex n)) :
    fieldWeight β s E V U=Real.exp (-β*E U)*(∏l : Link 4 n,rho s (mean U l) (V l))/
      (∏_l : Link 4 n,rho s (1:ℍ) 1) := by
  change Real.exp _=_
  rw [neg_add,Real.exp_add,←sum_neg_distrib,Real.exp_sum]
  have h (l : Link 4 n) : Real.exp (-relativeKernelCost s (mean U l) (V l))=
      rho s (mean U l) (V l)/rho s (1:ℍ) 1 := by
    rw [relativeKernelCost,neg_add,neg_neg,Real.exp_add,Real.exp_neg,
      Real.exp_log (rho_pos _ _ _),Real.exp_log (rho_pos _ _ _),div_eq_mul_inv]
  simp_rw [h]
  rw [prod_div_distrib,mul_div_assoc,neg_mul]

lemma fieldPartition_pos {n : ℕ} (β s : ℝ) (E : C(Field (doubleIndex n),ℝ)) (V : Field n) :
    0<(∫U,fieldWeight β s E V U) :=
  WilsonBlockElimination.partition_pos volume _ (fun _=>Real.exp_pos _)

lemma normalized_fieldWeight_eq_kernel {n : ℕ} (β s : ℝ) (E : C(Field (doubleIndex n),ℝ))
    (V : Field n) (F : C(Field (doubleIndex n),ℝ)) :
    (∫U,F U*fieldWeight β s E V U)/(∫U,fieldWeight β s E V U)=
      (∫U,F U*(Real.exp (-β*E U)*(∏l : Link 4 n,rho s (mean U l) (V l))))/
        (∫U,Real.exp (-β*E U)*(∏l : Link 4 n,rho s (mean U l) (V l))) := by
  simp only [fieldWeight_eq_kernel,←mul_div_assoc,integral_div]
  exact div_div_div_cancel_right₀ (prod_ne_zero_iff.mpr (fun _ _=>(rho_pos _ _ _).ne')) _ _

lemma fieldWeight_gaugeFix {n : ℕ} (β s : ℝ) (E : C(Field (doubleIndex n),ℝ))
    (hE : ∀U,E (gaugeFix U)=E U) (V : Field n) (U : Field (doubleIndex n)) :
    fieldWeight β s E V (gaugeFix U)=fieldWeight β s E V U := by
  simp only [fieldWeight,ContinuousMap.coe_mk,hE,SU2WilsonAveragedGauge.mean_gaugeFix]

/-- The full-Haar conditional source estimate. The entropy counts every free
coordinate, rather than only the support of the source. Flat retained fields
may have nontrivial torus holonomy. -/
theorem field_source {n : ℕ} {β s t : ℝ} (hβ : 0<β)
    (hs : 4*β≤s) (hs8 : s≤8*β) (ht : t≤1/2)
    (E : C(Field (doubleIndex n),ℝ))
    (hElo : ∀U,wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U≤E U)
    (hEhi : ∀U,E U≤referenceUpper*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U)
    (hEg : ∀U,E (gaugeFix U)=E U)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (F : C(Field (doubleIndex n),ℝ)) (hF : ∀U,0≤F U ∧ F U≤E U)
    (hFg : ∀U,F (gaugeFix U)=F U) :
    (∫U,Real.exp (t*β*F U)*fieldWeight β s E V U)/(∫U,fieldWeight β s E V U)≤
      Real.exp (entropyPerCoordinate*Fintype.card (RootIndex n)) := by
  let FR : C(RootConfig n,ℝ):=⟨fun u=>F (rootedSection n V u),by fun_prop⟩
  have h:=rooted_source hβ hs hs8 ht E hElo hEhi V hV FR (fun u=>hF _)
  have hnum:=integral_rootedSection n V
    (⟨fun U=>Real.exp (t*β*F U)*fieldWeight β s E V U,by fun_prop⟩ : C(Field (doubleIndex n),ℝ))
    (fun U=>by simp only [ContinuousMap.coe_mk,hFg,fieldWeight_gaugeFix β s E hEg V U])
  have hden:=integral_rootedSection n V (fieldWeight β s E V) (fieldWeight_gaugeFix β s E hEg V)
  change (∫U,Real.exp (t*β*F U)*fieldWeight β s E V U)=_ at hnum
  rw [hnum,hden]
  exact h

/-- The actual Wilson starting action satisfies the estimate, with no fitted
reference or Gaussian replacement. -/
theorem wilson_field_source {n : ℕ} {β s t : ℝ} (hβ : 0<β)
    (hs : 4*β≤s) (hs8 : s≤8*β) (ht : t≤1/2)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (F : C(Field (doubleIndex n),ℝ))
    (hF : ∀U,0≤F U ∧ F U≤SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U)
    (hFg : ∀U,F (gaugeFix U)=F U) :
    (∫U,Real.exp (t*β*F U)*fieldWeight β s (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V U)/
      (∫U,fieldWeight β s (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)) V U)≤
      Real.exp (entropyPerCoordinate*Fintype.card (RootIndex n)) :=
  field_source hβ hs hs8 ht _ (fun U=>(wilson_bounds U).1) (fun U=>(wilson_bounds U).2)
    (fun _U=>SU2WilsonAssembly.ScaleTwo.totalAction_gauge _ _ _) V hV F hF hFg

/-- The complete reference source, including all integer winding connectors. -/
theorem completed_field_source {n : ℕ} (j : ℕ) {β s t : ℝ} (hβ : 0<β)
    (hs : 4*β≤s) (hs8 : s≤8*β) (ht : t≤1/2)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫U,Real.exp (t*β*WilsonKineticWinding.integerEnergy j T U)*fieldWeight β s (completedReference j) V U)/
      (∫U,fieldWeight β s (completedReference j) V U)≤
      Real.exp (entropyPerCoordinate*Fintype.card (RootIndex n)) :=
  field_source hβ hs hs8 ht _ (fun U=>(completedReference_bounds j U).1)
    (fun U=>(completedReference_bounds j U).2)
    (fun U=>WilsonKineticWinding.integerEnergy_gauge j univ U _) V hV
    ⟨WilsonKineticWinding.integerEnergy j T,WilsonKineticWinding.continuous_integerEnergy j T⟩
    (fun U=>⟨WilsonKineticWinding.integerEnergy_nonneg j T U,
      WilsonKineticWinding.integerEnergy_mono j (subset_univ T) U⟩)
    (fun U=>WilsonKineticWinding.integerEnergy_gauge j T U _)

/-- The finite short-connector reference obeys the same full-Haar bound. -/
theorem short_field_source {n : ℕ} (j : ℕ) {β s t : ℝ} (hβ : 0<β)
    (hs : 4*β≤s) (hs8 : s≤8*β) (ht : t≤1/2)
    (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫U,Real.exp (t*β*WilsonKineticReference.energy j T U)*fieldWeight β s (shortReference j) V U)/
      (∫U,fieldWeight β s (shortReference j) V U)≤
      Real.exp (entropyPerCoordinate*Fintype.card (RootIndex n)) :=
  field_source hβ hs hs8 ht _ (fun U=>(shortReference_bounds j U).1)
    (fun U=>(shortReference_bounds j U).2)
    (fun U=>WilsonKineticReference.energy_gauge j _ univ U) V hV
    ⟨WilsonKineticReference.energy j T,WilsonKineticReference.continuous_energy j T⟩
    (fun U=>⟨WilsonKineticReference.energy_nonneg j T U,selected_energy_le (doubleIndex n) j T U⟩)
    (fun U=>WilsonKineticReference.energy_gauge j _ T U)

end Mettapedia.QuantumTheory.YangMills.WilsonRegionalNormalization
