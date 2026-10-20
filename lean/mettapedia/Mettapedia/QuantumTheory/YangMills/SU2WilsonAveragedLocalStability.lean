import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHistoryStability
import Mettapedia.QuantumTheory.YangMills.WilsonCovariantCutoff
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSpatialWeights
import Mettapedia.QuantumTheory.YangMills.WilsonWeightedAction

/-!
# Spatially local stability of the actual averaged Wilson step

An all-field finite-stencil estimate retains the actual cubic correction:
`S(block U) - Ecoherent <= 2^39 sum Vp^(3/2) + 2^32 Q`.
Every ordered path, connector, unitary frame and polar contact is kept.

If every translated radius-R tent support has fine Wilson action at most
`delta <= 2^(-200)` in every plane, the actual coarse force is paid by the
same reserve. For every coarse SU(2) field V,

`S(V) + (3/4)(Sfine-Ecoherent) <=
 Sfine + 2^60 sqrt(delta) Sfine / R^2 + (2^56+48) softPenalty(V,U)`.

The radius satisfies `2 <= R <= Lfine`. All constants precede volume,
fields and window centers. No small-total-action premise is used. The
kernel remains at its actual coupling; the comparison does not replace
a generated density by a bare Wilson law.

The weighted polar correction has an explicit positive fine-curvature
payment of norm at most `2^40`, with dependency radius six. Local cutoff
control pays the correction over any weighted coarse region inside the
stated buffer, independently of its size. At `delta <= 2^(-200)`, the
coefficients are `2^(-42)` for actual fine force and `2^(-25)/R^2` for the
explicit outer Wilson action. A rescaled plateau construction pays actual
fine force by the weighted coherent reserve and local boundary action. For fine action at most
`delta <= 2^(-200)` on the specified ball, `local_hard_descent` keeps the
leading coefficient one and half the reserve, with error
`2^72 sqrt(delta)/B^2`. Constants precede volume, center and field.

The positive auxiliary action `L_a = S_a - E_a/K` retains the actual
weighted Wilson force, including all scalar cutoff contacts. For every
`K >= 24576`, the actual two-field local soft comparison keeps a quarter
of the coherent reserve and has error
`(2^72 sqrt(delta) + 2^22/K) A_f/B^2`, with soft coefficient `K+48`.
Here `A_f` is the actual fine action on the explicit control ball and is
at most `delta <= 2^(-200)`; `0 < B <= Lfine`. The soft penalty is summed
over literal links touched by the coarse cutoff. Their path means have
norm at least one half as a consequence of the same local hypothesis.
The auxiliary action changes no density or kernel. Local control through
histories and identity-reference integrated entropy remain separate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open Finset
open scoped Classical Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability
open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonAveragedPaths
open SU2WilsonAveragedClassical SU2WilsonAveragedCurvature SU2WilsonAveragedDissipation
open SU2WilsonBlockIntegration WilsonBlockGauge WilsonCovariantEnergy WilsonActionTaylor WilsonWeightedAction

lemma relativeLink_cubic_local {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (l : Link 4 (doubleIndex n)) :
    potentialCubic (relativeLink U l)≤4096*∑p∈linkNeighborhood l,
      potentialCubic (potential (holonomy (fun i=>U (linkAt p i)))) := by
  let S:=∑p∈linkNeighborhood l,potential (holonomy (fun i=>U (linkAt p i)))
  let T:=∑p∈linkNeighborhood l,potentialCubic (potential (holonomy (fun i=>U (linkAt p i))))
  have hnS : 0≤S := sum_nonneg (fun _ _=>(potential_bounds _).1)
  have hnT : 0≤T := sum_nonneg (fun _ _=>potentialCubic_nonneg (potential_bounds _).1)
  have hr:=gaugeFix_relative_local_le length length_conjugate U l
  simp_rw [length_sq_potential] at hr
  rw [←mul_sum] at hr
  have hb : relativeLink U l≤64*S := by change 4*relativeLink U l≤_ at hr;dsimp only [S];linarith only [hr]
  have hc:=potentialCubic_mono (relativeLink_nonneg U l) hb
  rw [potentialCubic_sixtyFour hnS] at hc
  have hs:=potentialCubic_sum_le (linkNeighborhood l)
    (fun p=>potential (holonomy (fun i=>U (linkAt p i)))) (fun _ _=>(potential_bounds _).1)
  have hcard : ((linkNeighborhood l).card : ℝ)≤8 := by exact_mod_cast card_linkNeighborhood_le l
  have ht:=mul_le_mul_of_nonneg_right hcard hnT
  change potentialCubic S≤((linkNeighborhood l).card : ℝ)*T at hs
  change potentialCubic (relativeLink U l)≤4096*T
  nlinarith only [hc,hs,ht]

lemma sum_relativeLink_cubic_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑l,potentialCubic (relativeLink U l))≤2097152*cubicPotentialEnergy U := by
  have h:=sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 (doubleIndex n))))=>relativeLink_cubic_local U l)
  rw [←mul_sum] at h
  have hc:=sum_linkNeighborhood_le
    (fun p : Plaquette 4 (doubleIndex n)=>potentialCubic (potential (holonomy (fun i=>U (linkAt p i)))))
    (fun _=>potentialCubic_nonneg (potential_bounds _).1)
  change (∑l,∑p∈linkNeighborhood l,potentialCubic (potential (holonomy (fun i=>U (linkAt p i)))))≤512*cubicPotentialEnergy U at hc
  nlinarith only [h,hc]

lemma path_potential_cubic_stencil_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (l : Link 4 n) (b : PathIndex) :
    potentialCubic (potential (path U l b*(blockField U l)⁻¹))≤
      8*(potentialCubic (relativeLink U (MaxwellAveragedBlock.cellPoint l.1 b,l.2))+
        potentialCubic (relativeLink U (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2))) := by
  have ha:=relativeLink_nonneg U (MaxwellAveragedBlock.cellPoint l.1 b,l.2)
  have hb:=relativeLink_nonneg U (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2)
  have h0:=potentialCubic_mono (potential_bounds _).1 (path_potential_le U l b)
  have h1:=potentialCubic_two_le (add_nonneg ha hb)
  have h2:=potentialCubic_add_le ha hb
  nlinarith only [h0,h1,h2]

lemma sum_paths_cubic_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑l : Link 4 n,∑b : PathIndex,potentialCubic (potential (path U l b*(blockField U l)⁻¹)))≤
      16*∑e,potentialCubic (relativeLink U e) := by
  have hp (l : Link 4 n) (b : PathIndex) :
      potentialCubic (potential (path U l b*(blockField U l)⁻¹))≤
        8*(potentialCubic (relativeLink U (MaxwellAveragedBlock.cellPoint l.1 b,l.2))+
          potentialCubic (relativeLink U (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2))) := path_potential_cubic_stencil_le U l b
  have hfirst : (∑l : Link 4 n,∑b : PathIndex,
      potentialCubic (relativeLink U (MaxwellAveragedBlock.cellPoint l.1 b,l.2)))=
        ∑e,potentialCubic (relativeLink U e) := by
    simp only [Fintype.sum_prod_type]
    rw [sum_comm,sum_comm (s:=univ) (t:=(univ : Finset (Fin 4)))]
    apply sum_congr rfl
    intro μ _
    exact MaxwellAveragedBlock.sum_cells (fun z=>potentialCubic (relativeLink U (z,μ)))
  have hsecond : (∑l : Link 4 n,∑b : PathIndex,
      potentialCubic (relativeLink U (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2)))=
        ∑e,potentialCubic (relativeLink U e) := by
    simp only [Fintype.sum_prod_type]
    rw [sum_comm,sum_comm (s:=univ) (t:=(univ : Finset (Fin 4)))]
    apply sum_congr rfl
    intro μ _
    exact MaxwellAveragedBlock.sum_cells_shift (fun z=>potentialCubic (relativeLink U (z,μ))) (step μ)
  have h:=sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>
    sum_le_sum (fun b (_ : b∈(univ : Finset PathIndex))=>hp l b))
  simp only [←mul_sum,sum_add_distrib] at h
  rw [hfirst,hsecond] at h
  linarith only [h]

lemma meanDefect_cubic_stencil_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (l : Link 4 n) :
    potentialCubic (meanDefect U l)≤16*∑b : PathIndex,
      potentialCubic (potential (path U l b*(blockField U l)⁻¹)) := by
  rw [meanDefect_eq]
  have h:=potentialCubic_weighted_sum_le (univ : Finset PathIndex)
    (fun b=>potential (path U l b*(blockField U l)⁻¹)) (fun _ _=>(potential_bounds _).1)
    (by norm_num : (0:ℝ)≤1/16) (by norm_num : (1/16:ℝ)≤1)
  norm_num only [card_univ,PathIndex,MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_ofNat,Nat.cast_pow] at h
  exact h

lemma sum_meanDefect_cubic_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑l : Link 4 n,potentialCubic (meanDefect U l))≤536870912*cubicPotentialEnergy U := by
  have hp (l : Link 4 n) : potentialCubic (meanDefect U l)≤
      16*∑b : PathIndex,potentialCubic (potential (path U l b*(blockField U l)⁻¹)) := meanDefect_cubic_stencil_le U l
  have h:=sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>hp l)
  rw [←mul_sum] at h
  have hP:=sum_paths_cubic_le U
  have hR:=sum_relativeLink_cubic_le U
  nlinarith only [h,hP,hR]

lemma defectBudget_cubic_stencil_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (p : Plaquette 4 n) :
    potentialCubic (defectBudget U p)≤4*∑i : Fin 4,potentialCubic (meanDefect U (linkAt p i)) := by
  have h:=potentialCubic_sum_le (univ : Finset (Fin 4)) (fun i=>meanDefect U (linkAt p i))
    (fun _ _=>meanDefect_nonneg U _)
  norm_num only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at h
  exact h

lemma sum_defectBudget_cubic_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑p : Plaquette 4 n,potentialCubic (defectBudget U p))≤17179869184*cubicPotentialEnergy U := by
  have hp (p : Plaquette 4 n) : potentialCubic (defectBudget U p)≤
      4*∑i : Fin 4,potentialCubic (meanDefect U (linkAt p i)) := defectBudget_cubic_stencil_le U p
  have h:=sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n)))=>hp p)
  rw [←mul_sum,sum_linkAt_total (fun l : Link 4 n=>potentialCubic (meanDefect U l))] at h
  have hm:=sum_meanDefect_cubic_le U
  have hn:=cubicPotentialEnergy_nonneg U
  nlinarith only [h,hm,hn]

lemma sourceBudget_cubic_stencil_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (p : Plaquette 4 n) :
    potentialCubic (sourceBudget U p)≤64*∑b : PathIndex,∑i : Fin 4,
      potentialCubic (potential (holonomy (fun j=>U (linkAt (rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i) j)))) := by
  have h:=potentialCubic_weighted_sum_le (univ : Finset (PathIndex×Fin 4))
    (fun bi=>potential (holonomy (fun j=>U (linkAt (rectangleSource (MaxwellAveragedBlock.cellPoint p.1 bi.1) p.2 bi.2) j))))
    (fun _ _=>(potential_bounds _).1) (by norm_num : (0:ℝ)≤1/16) (by norm_num : (1/16:ℝ)≤1)
  norm_num only [card_univ,Fintype.card_prod,PathIndex,MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  simpa only [sourceBudget,Fintype.sum_prod_type] using h

lemma sum_sourceBudget_cubic_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑p : Plaquette 4 n,potentialCubic (sourceBudget U p))≤256*cubicPotentialEnergy U := by
  have hp (p : Plaquette 4 n) : potentialCubic (sourceBudget U p)≤
      64*∑b : PathIndex,∑i : Fin 4,
        potentialCubic (potential (holonomy (fun j=>U (linkAt (rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i) j)))) := sourceBudget_cubic_stencil_le U p
  have h:=sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n)))=>hp p)
  rw [←mul_sum,sum_rectangleSources
    (fun p : Plaquette 4 (doubleIndex n)=>potentialCubic (potential (holonomy (fun j=>U (linkAt p j)))))] at h
  change (∑p : Plaquette 4 n,potentialCubic (sourceBudget U p))≤64*(4*cubicPotentialEnergy U) at h
  linarith only [h]


lemma polar_error_pointwise_cubic {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (p : Plaquette 4 n) :
    potential (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))-(1/2:ℝ)*‖coherentChord U p‖^2≤
      16*potentialCubic (sourceBudget U p)+16*potentialCubic (defectBudget U p)+8*defectBudget U p^2 := by
  let S:=sourceBudget U p
  let D:=defectBudget U p
  let c:=coherentChord U p
  let e:=blockChordError U p
  have hnS : 0≤S := sourceBudget_nonneg U p
  have hnD : 0≤D := defectBudget_nonneg U p
  have hc2:=norm_coherentChord_sq_le U p
  have hc : ‖c‖≤4*Real.sqrt S := by
    apply (sq_le_sq₀ (norm_nonneg c) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hnS]
    change ‖c‖^2≤8*S at hc2
    nlinarith only [hc2,hnS]
  have he : ‖e‖≤4*D := norm_blockChordError_le U p
  have hprod:=mul_le_mul hc he (norm_nonneg e) (by positivity : 0≤4*Real.sqrt S)
  have hcross:=sqrt_cross_le hnS hnD
  have he2: ‖e‖^2≤16*D^2 := by
    have hs:=(sq_le_sq₀ (norm_nonneg e) (mul_nonneg (by norm_num) hnD)).mpr he
    nlinarith only [hs]
  have heq : plaquetteChord (SU2WilsonAveragedJets.block U) p=c+e := by
    dsimp only [c,e,blockChordError]
    abel
  have hnorm:=norm_add_sq_real c e
  rw [←heq] at hnorm
  have hinner: inner ℝ c e≤‖c‖*‖e‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hchord : ‖plaquetteChord (SU2WilsonAveragedJets.block U) p‖^2=
      2*potential (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i))) := by
    exact norm_quaternion_sub_one_sq _
  change potential (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))-(1/2:ℝ)*‖c‖^2≤
    16*potentialCubic S+16*potentialCubic D+8*D^2
  nlinarith only [hprod,hcross,he2,hnorm,hinner,hchord]

/-- A finite-range cubic majorant for the actual polar correction. -/
theorem polar_error_local_cubic {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.block U)-coherentAction U≤
      549755813888*cubicPotentialEnergy U+4294967296*quarticEnergy U := by
  have hp:=sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n)))=>polar_error_pointwise_cubic U p)
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum] at hp
  rw [←SU2WilsonAssembly.ScaleTwo.totalAction_apply] at hp
  have hcoh : (1/2:ℝ)*(∑p : Plaquette 4 n,‖coherentChord U p‖^2)=coherentAction U := rfl
  rw [hcoh] at hp
  have hS:=sum_sourceBudget_cubic_le U
  have hD:=sum_defectBudget_cubic_le U
  have hD2:=sum_defectBudget_sq_le U
  have hn:=cubicPotentialEnergy_nonneg U
  nlinarith only [hp,hS,hD,hD2,hn]

/-- An extensive actual one-step reserve from uniformly local curvature control. -/
theorem local_action_force_reserve {n R : ℕ} (hR : R≤doubleIndex n+3) (hRtwo : 2≤R)
    (U : Link 4 (doubleIndex n) → SU2) {δ : ℝ} (hδ : 0≤δ) (hδsmall : δ≤1/(2:ℝ)^200)
    (hlocal : ∀c : Site 4 (doubleIndex n),∀μ ν : Fin 4,μ<ν →
      localPlaneAction U (WilsonLatticeWindows.window (doubleIndex n) R) c μ ν≤δ) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.block U)+
      wilsonForceEnergy (SU2WilsonAveragedJets.block U)/72057594037927936+
        (3/4:ℝ)*(SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U-coherentAction U)≤
      SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U+
        1152921504606846976*Real.sqrt δ*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U/(R : ℝ)^2 := by
  let S:=SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U
  let M:=WilsonBianchi.curvatureEnergy U
  let G:=gradientEnergy U (curvature U)
  let D:=covariantCurvatureEnergy U
  let Q:=quarticEnergy U
  let C:=cubicPotentialEnergy U
  let x:=Real.sqrt δ
  let r : ℝ := R
  let a : ℝ := 72*549755813888*x+144*(4294967296+1/256)*δ+1/549755813888
  let b : ℝ := 4096*549755813888*x+8192*(4294967296+1/256)*δ
  let X:=SU2WilsonAssembly.ScaleTwo.totalAction n (SU2WilsonAveragedJets.block U)-coherentAction U+
    wilsonForceEnergy (SU2WilsonAveragedJets.block U)/72057594037927936
  have hnS : 0≤S := SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ U
  have hnM : 0≤M := WilsonBianchi.curvatureEnergy_nonneg U
  have hnG : 0≤G := gradientEnergy_nonneg U _
  have hnD : 0≤D := sum_nonneg (fun _ _=>add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hnx : 0≤x := Real.sqrt_nonneg _
  have hnr : 0<r := Nat.cast_pos.mpr (by omega : 0<R)
  have hna : 0≤a := by dsimp only [a];positivity
  have hM : M≤2*S := curvatureEnergy_le_action U
  have hδone : δ≤1 := hδsmall.trans (by norm_num)
  have hCQ:=local_cubic_quartic_tent hR hRtwo U hδ hδone hlocal
  change C≤72*x*G+2048*x*M/r^2 ∧ Q≤144*δ*G+4096*δ*M/r^2 at hCQ
  have hMrat : M/r^2≤2*S/r^2 := div_le_div_of_nonneg_right hM (sq_nonneg r)
  have hMC:=mul_le_mul_of_nonneg_left hMrat (mul_nonneg (by norm_num : (0:ℝ)≤2048) hnx)
  have hMQ:=mul_le_mul_of_nonneg_left hMrat (mul_nonneg (by norm_num : (0:ℝ)≤4096) hδ)
  have hC : C≤72*x*G+4096*x*S/r^2 := by
    have he : 2048*x*M/r^2=2048*x*(M/r^2) := by ring
    rw [he] at hCQ
    calc
      _≤72*x*G+2048*x*(M/r^2) := hCQ.1
      _≤72*x*G+2048*x*(2*S/r^2) := add_le_add le_rfl hMC
      _=_ := by ring
  have hQ : Q≤144*δ*G+8192*δ*S/r^2 := by
    have he : 4096*δ*M/r^2=4096*δ*(M/r^2) := by ring
    rw [he] at hCQ
    calc
      _≤144*δ*G+4096*δ*(M/r^2) := hCQ.2
      _≤144*δ*G+4096*δ*(2*S/r^2) := add_le_add le_rfl hMQ
      _=_ := by ring
  have hg:=local_gradient_tent hR hRtwo U hδ (hδsmall.trans (by norm_num)) hlocal
  change G≤4*D+8388608*x*M/r^2 at hg
  have hMg:=mul_le_mul_of_nonneg_left hMrat (mul_nonneg (by norm_num : (0:ℝ)≤8388608) hnx)
  have hG : G≤4*D+16777216*x*S/r^2 := by
    calc
      _≤4*D+8388608*x*(M/r^2) := by simpa only [mul_div_assoc] using hg
      _≤4*D+8388608*x*(2*S/r^2) := add_le_add le_rfl hMg
      _=_ := by ring
  have he:=polar_error_local_cubic U
  have hf:=coarse_force_energy_le U
  have hX : X≤a*G+b*S/r^2 := by
    dsimp only [X,a,b]
    change _≤549755813888*C+4294967296*Q at he
    change _≤131072*G+281474976710656*Q at hf
    have hc:=mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ)≤549755813888)
    have hq:=mul_le_mul_of_nonneg_left hQ (by norm_num : (0:ℝ)≤4294967296+1/256)
    have hfd : wilsonForceEnergy (SU2WilsonAveragedJets.block U)/72057594037927936≤
        G/549755813888+Q/256 := by nlinarith only [hf]
    have hbase : X≤549755813888*C+(4294967296+1/256)*Q+G/549755813888 := by
      dsimp only [X]
      linarith only [he,hfd]
    dsimp only [X] at hbase
    calc
      _≤549755813888*(72*x*G+4096*x*S/r^2)+
          (4294967296+1/256)*(144*δ*G+8192*δ*S/r^2)+G/549755813888 := by
        linarith only [hbase,hc,hq]
      _=_ := by ring
  have hx : x≤1/(2:ℝ)^100 := by
    apply (Real.sqrt_le_left (by positivity : (0:ℝ)≤1/(2:ℝ)^100)).mpr
    simpa only [div_pow,one_pow,←pow_mul,show (100:ℕ)*2=200 from by decide] using hδsmall
  have hδx : δ≤x := by
    have heq:=Real.sq_sqrt hδ
    change x^2=δ at heq
    nlinarith only [heq,hx,hnx]
  have ha : a≤1/256 := by dsimp only [a];nlinarith only [hx,hδsmall]
  have hb : b≤4503599627370496*x := by dsimp only [b];nlinarith only [hδx,hnx]
  have ht : 0≤x*S/r^2 := by positivity
  have hGa:=mul_le_mul_of_nonneg_left hG hna
  have hDa:=mul_le_mul_of_nonneg_right ha hnD
  have hTa:=mul_le_mul_of_nonneg_right ha (by positivity : 0≤16777216*x*S/r^2)
  have hTb:=mul_le_mul_of_nonneg_right hb (div_nonneg hnS (sq_nonneg r))
  have hfinal : X≤D/64+1152921504606846976*x*S/r^2 := by
    have heq : b*S/r^2=b*(S/r^2) := by ring
    rw [heq] at hX
    have heqG : a*(4*D+16777216*x*S/r^2)=4*(a*D)+a*(16777216*x*S/r^2) := by ring
    rw [heqG] at hGa
    have htotal : X≤D/64+4503599627436032*(x*S/r^2) := by
      have hnormal : (4503599627370496*x)*(S/r^2)=4503599627370496*(x*S/r^2) := by ring
      rw [hnormal] at hTb
      have hnormT : (1/256:ℝ)*(16777216*x*S/r^2)=65536*(x*S/r^2) := by ring
      rw [hnormT] at hTa
      nlinarith only [hX,hGa,hDa,hTa,hTb]
    have hconst:=mul_le_mul_of_nonneg_right (show (4503599627436032:ℝ)≤1152921504606846976 from by norm_num) ht
    calc
      _≤D/64+4503599627436032*(x*S/r^2) := htotal
      _≤D/64+1152921504606846976*(x*S/r^2) := by linarith only [hconst]
      _=_ := by ring
  have hd:=covariant_quartic_energy_le_rectangle_loss U
  have hc:=coherentAction_le_loopAction U
  have hq:=quarticEnergy_nonneg U
  change 1/4*Q+1/16*D≤_ at hd
  change _≤S+1152921504606846976*x*S/r^2
  dsimp only [X] at hfinal
  nlinarith only [hfinal,hd,hc,hq]

theorem local_action_soft_comparison {n R : ℕ} (hR : R≤doubleIndex n+3) (hRtwo : 2≤R)
    (U : Link 4 (doubleIndex n) → SU2) {δ : ℝ} (hδ : 0≤δ) (hδsmall : δ≤1/(2:ℝ)^200)
    (hlocal : ∀c : Site 4 (doubleIndex n),∀μ ν : Fin 4,μ<ν →
      localPlaneAction U (WilsonLatticeWindows.window (doubleIndex n) R) c μ ν≤δ)
    (V : Link 4 n → SU2) :
    SU2WilsonAssembly.ScaleTwo.totalAction n V+
      (3/4:ℝ)*(SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U-coherentAction U)≤
      SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U+
        1152921504606846976*Real.sqrt δ*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U/(R : ℝ)^2+
          72057594037927984*softPenalty V U := by
  have hM (l : Link 4 n) : (1/2:ℝ)≤‖mean U l‖ :=
    norm_mean_ge_half U hδ (hδsmall.trans (by norm_num))
      (potential_le_of_tent_local (by omega : 0<R) U hlocal) l
  have hdist:=sum_chord_sq_le_softPenalty U V hM
  have h:=action_comparison_force V (SU2WilsonAveragedJets.block U)
    (by norm_num : (0:ℝ)<72057594037927936)
  have hb:=local_action_force_reserve hR hRtwo U hδ hδsmall hlocal
  have hs:=mul_le_mul_of_nonneg_left hdist
    (by norm_num : (0:ℝ)≤72057594037927936/4+12)
  linarith only [h,hb,hs]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedClassical SU2WilsonAveragedPaths SU2WilsonAveragedCurvature SU2WilsonAveragedDissipation
open SU2WilsonBlockIntegration WilsonBlockGauge
open WilsonCovariantEnergy

lemma weighted_relative_cubic_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {a : Link 4 (doubleIndex n) → ℝ} (ha : ∀e,0≤a e) :
    (∑e,a e*potentialCubic (relativeLink U e))≤4096*∑q,neighborhoodPull a q*
      potentialCubic (potential (holonomy (fun j=>U (linkAt q j)))) := by
  have h:=weighted_sum_mul_bound a (fun e=>potentialCubic (relativeLink U e))
    (fun e=>∑q∈linkNeighborhood e,potentialCubic (potential (holonomy (fun j=>U (linkAt q j)))))
    4096 ha (relativeLink_cubic_local U)
  rw [←neighborhoodPull_pairing] at h
  exact h

lemma weighted_paths_cubic_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {a : Link 4 n → ℝ} (ha : ∀l,0≤a l) :
    (∑l : Link 4 n,∑b : PathIndex,a l*potentialCubic (potential (path U l b*(blockField U l)⁻¹)))≤
      8*∑e,pathLinkPull a e*potentialCubic (relativeLink U e) := by
  have h:=weighted_sum_mul_bound (fun t : Link 4 n×PathIndex=>a t.1)
    (fun t=>potentialCubic (potential (path U t.1 t.2*(blockField U t.1)⁻¹)))
    (fun t=>potentialCubic (relativeLink U (MaxwellAveragedBlock.cellPoint t.1.1 t.2,t.1.2))+
      potentialCubic (relativeLink U (MaxwellAveragedBlock.cellPoint t.1.1 t.2+step t.1.2,t.1.2)))
    8 (fun t=>ha t.1) (fun t=>path_potential_cubic_stencil_le U t.1 t.2)
  simp only [Fintype.sum_prod_type] at h
  have hp:=pathLinkPull_pairing a (fun e=>potentialCubic (relativeLink U e))
  simp only [Fintype.sum_prod_type] at hp
  rw [←hp] at h
  simpa only [Fintype.sum_prod_type] using h

lemma weighted_meanDefect_cubic_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {a : Link 4 n → ℝ} (ha : ∀l,0≤a l) :
    (∑l,a l*potentialCubic (meanDefect U l))≤524288*∑q,
      neighborhoodPull (pathLinkPull a) q*potentialCubic (potential (holonomy (fun j=>U (linkAt q j)))) := by
  have hm:=weighted_sum_mul_bound a (fun l=>potentialCubic (meanDefect U l))
    (fun l=>∑b : PathIndex,potentialCubic (potential (path U l b*(blockField U l)⁻¹)))
    16 ha (meanDefect_cubic_stencil_le U)
  have hp:=weighted_paths_cubic_le U ha
  simp only [←mul_sum] at hp
  have hr:=weighted_relative_cubic_le U (pathLinkPull_nonneg ha)
  nlinarith only [hm,hp,hr]

lemma weighted_defectBudget_cubic_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p) :
    (∑p,w p*potentialCubic (defectBudget U p))≤12582912*∑q,
      neighborhoodPull (pathLinkPull (linkShare w)) q*
        potentialCubic (potential (holonomy (fun j=>U (linkAt q j)))) := by
  have hd:=weighted_sum_mul_bound w (fun p=>potentialCubic (defectBudget U p))
    (fun p=>∑i : Fin 4,potentialCubic (meanDefect U (linkAt p i))) 4 hw (defectBudget_cubic_stencil_le U)
  have hp:=linkShare_pairing w (fun l=>potentialCubic (meanDefect U l))
  have hm:=weighted_meanDefect_cubic_le U (linkShare_nonneg hw)
  nlinarith only [hd,hp,hm]

lemma weighted_sourceBudget_cubic_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p) :
    (∑p,w p*potentialCubic (sourceBudget U p))≤256*∑q,rectanglePull w q*
      potentialCubic (potential (holonomy (fun j=>U (linkAt q j)))) := by
  have hs:=weighted_sum_mul_bound w (fun p=>potentialCubic (sourceBudget U p))
    (fun p=>∑b : PathIndex,∑i : Fin 4,
      potentialCubic (potential (holonomy (fun j=>U (linkAt (rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i) j)))))
    64 hw (sourceBudget_cubic_stencil_le U)
  have hp:=rectanglePull_pairing w (fun q=>potentialCubic (potential (holonomy (fun j=>U (linkAt q j)))))
  simp only [←mul_sum] at hp
  nlinarith only [hs,hp]

lemma meanDefect_le_two {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (l : Link 4 n) :
    meanDefect U l≤2 := by
  rw [meanDefect_eq]
  have h:=sum_le_sum (fun b (_ : b∈(univ : Finset PathIndex))=>(potential_bounds (path U l b*(blockField U l)⁻¹)).2)
  simp only [sum_const,card_univ,nsmul_eq_mul] at h
  norm_num only [PathIndex,MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at h
  linarith only [h]

lemma defectBudget_le_eight {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (p : Plaquette 4 n) :
    defectBudget U p≤8 := by
  have h:=sum_le_sum (fun i (_ : i∈(univ : Finset (Fin 4)))=>meanDefect_le_two U (linkAt p i))
  norm_num only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  exact h

lemma square_le_four_cubic {v : ℝ} (hv : 0≤v) (h8 : v≤8) : v^2≤4*potentialCubic v := by
  have hs : Real.sqrt v≤4 := (Real.sqrt_le_left (by norm_num)).mpr (h8.trans (by norm_num))
  calc
    _=v*(Real.sqrt v*Real.sqrt v) := by rw [Real.mul_self_sqrt hv,pow_two]
    _≤v*(4*Real.sqrt v) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg v)) hv
    _=_ := by unfold potentialCubic;ring

theorem weighted_polar_error_cubic {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {w : Plaquette 4 n → ℝ} (hw : ∀p,0≤w p) :
    (∑p : Plaquette 4 n,w p*(potential (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))-
      (1/2:ℝ)*‖coherentChord U p‖^2))≤
      ∑q : Plaquette 4 (doubleIndex n),polarCubicPull w q*
        potentialCubic (potential (holonomy (fun i=>U (linkAt q i)))) := by
  have hp (p : Plaquette 4 n) :
      potential (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))-(1/2:ℝ)*‖coherentChord U p‖^2≤
        16*potentialCubic (sourceBudget U p)+48*potentialCubic (defectBudget U p) := by
    have h:=polar_error_pointwise_cubic U p
    have hd:=square_le_four_cubic (defectBudget_nonneg U p) (defectBudget_le_eight U p)
    linarith only [h,hd]
  have hs:=sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n)))=>mul_le_mul_of_nonneg_left (hp p) (hw p))
  have he (p : Plaquette 4 n) : w p*(16*potentialCubic (sourceBudget U p)+48*potentialCubic (defectBudget U p))=
      16*(w p*potentialCubic (sourceBudget U p))+48*(w p*potentialCubic (defectBudget U p)) := by ring
  simp_rw [he,sum_add_distrib,←mul_sum] at hs
  have hS:=weighted_sourceBudget_cubic_le U hw
  have hD:=weighted_defectBudget_cubic_le U hw
  simp only [polarCubicPull,add_mul,mul_assoc,sum_add_distrib,←mul_sum]
  nlinarith only [hs,hS,hD]

theorem weighted_polar_error_cutoff {n R : ℕ} (hR : 0<R) (U : Link 4 (doubleIndex n) → SU2)
    {w : Plaquette 4 n → ℝ} (hw0 : ∀p,0≤w p) (hw1 : ∀p,w p≤1)
    (c : Site 4 (doubleIndex n))
    (hnear : ∀p : Plaquette 4 n,0<w p →
      dist ((doubleSite p.1,0) : Link 4 (doubleIndex n)) (c,0)≤(R : ℝ)/2-6) :
    (∑p : Plaquette 4 n,w p*(potential (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))-
      (1/2:ℝ)*‖coherentChord U p‖^2))≤
      281474976710656*cutoffCubic U (WilsonLatticeWindows.normalizedWindow (doubleIndex n) R) c := by
  let chi:=WilsonLatticeWindows.normalizedWindow (doubleIndex n) R
  let v : Plaquette 4 (doubleIndex n) → ℝ := fun q=>potentialCubic (potential (holonomy (fun j=>U (linkAt q j))))
  have hv (q : Plaquette 4 (doubleIndex n)) : 0≤v q := potentialCubic_nonneg (potential_bounds _).1
  have hp (q : Plaquette 4 (doubleIndex n)) :
      polarCubicPull w q*v q≤281474976710656*((chi (q.1-c))^2*v q) := by
    by_cases hq : 0<polarCubicPull w q
    · obtain ⟨p,hp,hd⟩:=polarCubicPull_locality hw0 q hq
      have hb:=hnear p hp
      have hdist : dist (linkAt q 0) ((c,0) : Link 4 (doubleIndex n))≤(R : ℝ)/2 := by
        have h:=dist_triangle (linkAt q 0) ((doubleSite p.1,0) : Link 4 (doubleIndex n)) (c,0)
        linarith only [h,hd,hb]
      have hc:=WilsonLatticeWindows.normalizedWindow_interior_dist hR (linkAt q 0) ((c,0) : Link 4 (doubleIndex n)) hdist
      change (1/16:ℝ)≤chi (q.1-c) at hc
      have hsq : (1/256:ℝ)≤(chi (q.1-c))^2 := by nlinarith only [hc,sq_nonneg (chi (q.1-c)-1/16)]
      have hcoef : polarCubicPull w q≤281474976710656*(chi (q.1-c))^2 := by
        have hr:=polarCubicPull_le hw0 hw1 q
        nlinarith only [hsq,hr]
      have h:=mul_le_mul_of_nonneg_right hcoef (hv q)
      nlinarith only [h]
    · have hz : polarCubicPull w q=0 := le_antisymm (le_of_not_gt hq) (polarCubicPull_nonneg hw0 q)
      rw [hz,zero_mul]
      exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (hv q))
  have hs:=sum_le_sum (fun q (_ : q∈(univ : Finset (Plaquette 4 (doubleIndex n))))=>hp q)
  rw [←mul_sum] at hs
  have h:=weighted_polar_error_cubic U hw0
  change _≤∑q : Plaquette 4 (doubleIndex n),polarCubicPull w q*v q at h
  have hf:=h.trans hs
  rw [cutoffCubic_eq_plaquettes]
  exact hf

theorem weighted_polar_error_force_cutoff {n R : ℕ} (hR : R≤doubleIndex n+3) (hRpos : 0<R)
    (U : Link 4 (doubleIndex n) → SU2) {w : Plaquette 4 n → ℝ}
    (hw0 : ∀p,0≤w p) (hw1 : ∀p,w p≤1) (c : Site 4 (doubleIndex n))
    (hnear : ∀p : Plaquette 4 n,0<w p →
      dist ((doubleSite p.1,0) : Link 4 (doubleIndex n)) (c,0)≤(R : ℝ)/2-6)
    {δ : ℝ} (hδ : 0≤δ) (hδsmall : δ≤1/(2:ℝ)^40)
    (h0 : ∀μ ν : Fin 4,μ<ν → localPlaneAction U (WilsonLatticeWindows.window (doubleIndex n) R) c μ ν≤δ)
    (hp : ∀a μ ν : Fin 4,μ<ν → localPlaneAction U (WilsonLatticeWindows.window (doubleIndex n) R) (c+step a) μ ν≤δ)
    (hm : ∀a μ ν : Fin 4,μ<ν → localPlaneAction U (WilsonLatticeWindows.window (doubleIndex n) R) (c-step a) μ ν≤δ) :
    (∑p : Plaquette 4 n,w p*(potential (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))-
      (1/2:ℝ)*‖coherentChord U p‖^2))≤
      (2:ℝ)^58*Real.sqrt δ*cutoffForceEnergy U (WilsonLatticeWindows.normalizedWindow (doubleIndex n) R) c+
        (2:ℝ)^75*Real.sqrt δ*cutoffOuterAction U (WilsonLatticeWindows.window (doubleIndex n) R) c/(R : ℝ)^2 := by
  let chi:=WilsonLatticeWindows.normalizedWindow (doubleIndex n) R
  let A:=cutoffOuterAction U (WilsonLatticeWindows.window (doubleIndex n) R) c
  let F:=cutoffForceEnergy U chi c
  let B:=boundaryEnergy U chi c (curvature U)
  let M:=formEnergy (cutoffForm chi c (curvature U))
  let C:=cutoffCubic U chi c
  let x:=Real.sqrt δ
  let y:=A/(R : ℝ)^2
  have hnx : 0≤x := Real.sqrt_nonneg _
  have hnA : 0≤A := cutoffOuterAction_nonneg U _ _
  have hny : 0≤y := div_nonneg hnA (sq_nonneg _)
  have hxy : 0≤x*y := mul_nonneg hnx hny
  have he (z : Site 4 (doubleIndex n)) (μ ν : Fin 4) : localPlaneAction U chi z μ ν=
      localPlaneAction U (WilsonLatticeWindows.window (doubleIndex n) R) z μ ν :=
    localPlaneAction_normalizedWindow hRpos U z μ ν
  have hC0:=(wilson_cutoff_moments U chi c hδ hδsmall
    (fun μ ν hlt=>by rw [he];exact h0 μ ν hlt)
    (fun a μ ν hlt=>by rw [he];exact hp a μ ν hlt)
    (fun a μ ν hlt=>by rw [he];exact hm a μ ν hlt)).1
  have hC : C≤1024*x*F+8388608*x*B+33554432*x*(M/(doubleIndex n+3:ℝ)^2) := by
    simpa only [C,x,F,B,M,mul_div_assoc] using hC0
  have hB0:=boundaryEnergy_tent_action_le hRpos U c
  have hB : B≤2*y := by simpa only [B,y,A,mul_div_assoc] using hB0
  have hM0:=tent_cutoff_mass_le_outer_action hRpos U c
  change M≤2*A at hM0
  have hnM : 0≤M := sum_nonneg (fun _ _=>energy_nonneg _)
  have hL : (R : ℝ)≤doubleIndex n+3 := by exact_mod_cast hR
  have hMr : M/(doubleIndex n+3:ℝ)^2≤M/(R : ℝ)^2 := by
    apply div_le_div_of_nonneg_left hnM (sq_pos_of_pos (Nat.cast_pos.mpr hRpos))
    have hr0 : (0:ℝ)≤R := Nat.cast_nonneg R
    have hL0 : (0:ℝ)≤doubleIndex n+3 := by positivity
    nlinarith only [hL,hr0,hL0]
  have hM : M/(doubleIndex n+3:ℝ)^2≤2*y := by
    have h:=div_le_div_of_nonneg_right hM0 (sq_nonneg (R : ℝ))
    have h' : M/(R : ℝ)^2≤2*y := by simpa only [y,mul_div_assoc] using h
    exact hMr.trans h'
  have hBp:=mul_le_mul_of_nonneg_left hB (by positivity : 0≤8388608*x)
  have hMp:=mul_le_mul_of_nonneg_left hM (by positivity : 0≤33554432*x)
  have hfinal : C≤1024*x*F+134217728*x*y := by
    nlinarith only [hC,hBp,hMp,hxy]
  have hpolar:=weighted_polar_error_cutoff hRpos U hw0 hw1 c hnear
  have hpay:=mul_le_mul_of_nonneg_left hfinal (by norm_num : (0:ℝ)≤281474976710656)
  calc
    _≤281474976710656*C := hpolar
    _≤281474976710656*(1024*x*F+134217728*x*y) := hpay
    _=_ := by dsimp only [x,F,y,A,chi];ring

theorem weighted_polar_error_small_cutoff {n R : ℕ} (hR : R≤doubleIndex n+3) (hRpos : 0<R)
    (U : Link 4 (doubleIndex n) → SU2) {w : Plaquette 4 n → ℝ}
    (hw0 : ∀p,0≤w p) (hw1 : ∀p,w p≤1) (c : Site 4 (doubleIndex n))
    (hnear : ∀p : Plaquette 4 n,0<w p →
      dist ((doubleSite p.1,0) : Link 4 (doubleIndex n)) (c,0)≤(R : ℝ)/2-6)
    {δ : ℝ} (hδ : 0≤δ) (hδsmall : δ≤1/(2:ℝ)^200)
    (h0 : ∀μ ν : Fin 4,μ<ν → localPlaneAction U (WilsonLatticeWindows.window (doubleIndex n) R) c μ ν≤δ)
    (hp : ∀a μ ν : Fin 4,μ<ν → localPlaneAction U (WilsonLatticeWindows.window (doubleIndex n) R) (c+step a) μ ν≤δ)
    (hm : ∀a μ ν : Fin 4,μ<ν → localPlaneAction U (WilsonLatticeWindows.window (doubleIndex n) R) (c-step a) μ ν≤δ) :
    (∑p : Plaquette 4 n,w p*(potential (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))-
      (1/2:ℝ)*‖coherentChord U p‖^2))≤
      (1/(2:ℝ)^42)*cutoffForceEnergy U (WilsonLatticeWindows.normalizedWindow (doubleIndex n) R) c+
        (1/(2:ℝ)^25)*cutoffOuterAction U (WilsonLatticeWindows.window (doubleIndex n) R) c/(R : ℝ)^2 := by
  let chi:=WilsonLatticeWindows.normalizedWindow (doubleIndex n) R
  let A:=cutoffOuterAction U (WilsonLatticeWindows.window (doubleIndex n) R) c
  let F:=cutoffForceEnergy U chi c
  have hx : Real.sqrt δ≤1/(2:ℝ)^100 := by
    apply (Real.sqrt_le_left (by positivity : (0:ℝ)≤1/(2:ℝ)^100)).mpr
    simpa only [div_pow,one_pow,←pow_mul,show (100:ℕ)*2=200 from by decide] using hδsmall
  have hF : 0≤F := sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>by positivity))
  have hA : 0≤A := cutoffOuterAction_nonneg U _ _
  have hAF : 0≤A/(R : ℝ)^2 := div_nonneg hA (sq_nonneg _)
  have hcF : (2:ℝ)^58*Real.sqrt δ≤1/(2:ℝ)^42 := by
    norm_num at hx ⊢
    nlinarith only [hx]
  have hcA : (2:ℝ)^75*Real.sqrt δ≤1/(2:ℝ)^25 := by
    norm_num at hx ⊢
    nlinarith only [hx]
  have hFp:=mul_le_mul_of_nonneg_right hcF hF
  have hAp:=mul_le_mul_of_nonneg_right hcA hAF
  have h:=weighted_polar_error_force_cutoff hR hRpos U hw0 hw1 c hnear hδ
    (hδsmall.trans (by norm_num)) h0 hp hm
  calc
    _≤((2:ℝ)^58*Real.sqrt δ)*F+((2:ℝ)^75*Real.sqrt δ)*(A/(R : ℝ)^2) := by
      simpa only [F,A,chi,mul_div_assoc] using h
    _≤(1/(2:ℝ)^42)*F+(1/(2:ℝ)^25)*(A/(R : ℝ)^2) := add_le_add hFp hAp
    _=_ := by dsimp only [F,A,chi];ring

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability


namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability
open StrongCouplingCrossing WilsonDyadicGeometry WilsonLatticeWindows
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonAveragedClassical SU2WilsonAveragedPaths
open SU2WilsonAveragedCurvature SU2WilsonAveragedDissipation SU2WilsonBlockIntegration

def plateauPlaquetteWeight (n : ℕ) (P B : ℝ) (c : Site 4 n) (p : Plaquette 4 n) : ℝ :=
  (plateauWindow n P B (p.1-c))^2

def rescaledPlateauWeight (n : ℕ) (P B : ℝ) (c : Site 4 n) (x : Site 4 (doubleIndex n)) : ℝ :=
  (plateauWindow (doubleIndex n) (2*P+B/2+8) ((3/2)*B) (x-doubleSite c))^2

lemma rescaled_plateau_shift_weight {n : ℕ} {P B : ℝ} (hB : 0<B)
    (c : Site 4 n) (q : Plaquette 4 (doubleIndex n)) (δ : Fin 4) :
    rescaledPlateauWeight n P B c (q.1+step δ)≤
      32*cellLiftWeight (plateauPlaquetteWeight n P B c) q+32768/B^2 := by
  let t:=(MaxwellAveragedBlock.cellEquiv 4 n).symm q.1
  let y : Site 4 n:=t.1
  have hx : MaxwellAveragedBlock.cellPoint y t.2=q.1 :=
    (MaxwellAveragedBlock.cellEquiv 4 n).apply_symm_apply q.1
  have h1:=step_base_dist_le q.1 δ 0 0
  have h2:=cellPoint_base_dist_le y t.2 (0 : Fin 4) 0
  rw [hx] at h2
  have hn : dist ((q.1+step δ,0) : Link 4 (doubleIndex n)) (doubleSite y,0)≤8 :=
    (dist_triangle _ (q.1,0) _).trans (by linarith only [h1,h2])
  have h:=plateauWindow_scale_upper_centered (P:=P) hB (by norm_num : (0:ℝ)≤8)
    (q.1+step δ) y c hn
  let a:=plateauWindow n P B (y-c)
  let b:=plateauWindow (doubleIndex n) (2*P+B/2+8) ((3/2)*B)
    (q.1+step δ-doubleSite c)
  have ha : 0≤a := plateauWindow_nonneg _ _ _ _
  have hb : 0≤b := plateauWindow_nonneg _ _ _ _
  change b≤(4/3:ℝ)^4*(a+4*8/B) at h
  have hs:= (sq_le_sq₀ hb (by positivity : 0≤(4/3:ℝ)^4*(a+4*8/B))).mpr h
  have hcross : 0≤(a-32/B)^2 := sq_nonneg _
  change b^2≤32*a^2+32768/B^2
  have he : (32768:ℝ)/B^2=32*(32/B)^2 := by ring
  rw [he]
  norm_num only [show (4/3:ℝ)^4=256/81 by norm_num] at hs
  nlinarith only [hs,hcross,sq_nonneg a,sq_nonneg (32/B)]

theorem plateau_force_le_coherent_reserve {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {P B : ℝ} (hB : 0<B) (c : Site 4 n) :
    weightedForceEnergy U (rescaledPlateauWeight n P B c)≤3072*
      ((∑p : Plaquette 4 (doubleIndex n),rectanglePull (plateauPlaquetteWeight n P B c) p*
        potential (holonomy (fun i=>U (linkAt p i))))-
          weightedCoherentAction U (plateauPlaquetteWeight n P B c))+
      (393216/B^2)*forceBoundaryAction U (rescaledPlateauWeight n P B c) := by
  have h:=weighted_force_le_reserve_boundary U
    (w:=plateauPlaquetteWeight n P B c) (fun _=>sq_nonneg _)
    (v:=rescaledPlateauWeight n P B c) (fun _=>sq_nonneg _)
    (by norm_num : (0:ℝ)≤32) (div_nonneg (by norm_num : (0:ℝ)≤32768) (sq_nonneg B))
    (rescaled_plateau_shift_weight hB c)
  norm_num only at h
  convert h using 1 <;> ring

lemma polarCubicPull_plateau_le {n : ℕ} {P B : ℝ} (hB : 0<B) (c : Site 4 n)
    (q : Plaquette 4 (doubleIndex n)) :
    polarCubicPull (plateauPlaquetteWeight n P B c) q≤
      1099511627776*rescaledPlateauWeight n P B c q.1 := by
  apply polarCubicPull_local_bound q (sq_nonneg _)
  intro p hp
  have hh : dist ((q.1,0) : Link 4 (doubleIndex n)) (doubleSite p.1,0)≤8 := by
    have he : dist ((q.1,0) : Link 4 (doubleIndex n)) (doubleSite p.1,0)=
        dist (linkAt q 0) ((doubleSite p.1,0) : Link 4 (doubleIndex n)) := rfl
    rw [he]
    exact hp.trans (by norm_num)
  exact (sq_le_sq₀ (plateauWindow_nonneg _ _ _ _) (plateauWindow_nonneg _ _ _ _)).mpr
    (plateauWindow_scale_lower_centered hB q.1 p.1 c hh)

lemma rescaledPlateauWeight_support {n : ℕ} {P B : ℝ} (hP : 0≤P) (hB : 0<B)
    (c : Site 4 n) (x : Site 4 (doubleIndex n)) (hx : 0<rescaledPlateauWeight n P B c x) :
    dist ((x,0) : Link 4 (doubleIndex n)) (doubleSite c,0)≤2*P+2*B+8 := by
  have hphi : 0<plateauWindow (doubleIndex n) (2*P+B/2+8) ((3/2)*B) (x-doubleSite c) := by
    have hn:=plateauWindow_nonneg (doubleIndex n) (2*P+B/2+8) ((3/2)*B) (x-doubleSite c)
    change 0<(plateauWindow (doubleIndex n) (2*P+B/2+8) ((3/2)*B) (x-doubleSite c))^2 at hx
    nlinarith only [hn,hx]
  have h:=plateauWindow_support_dist (by positivity : 0≤2*P+B/2+8)
    (mul_pos (by norm_num : (0:ℝ)<3/2) hB) x (doubleSite c) hphi
  convert h using 1 <;> ring

lemma plateau_forceBoundaryAction_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {P B : ℝ} (hP : 0≤P) (hB : 0<B) (c : Site 4 n) :
    forceBoundaryAction U (rescaledPlateauWeight n P B c)≤
      4*ballWilsonAction U (doubleSite c) (2*P+2*B+64) := by
  have h:=forceBoundaryAction_le_ball U (rescaledPlateauWeight n P B c) (doubleSite c)
    (2*P+2*B+8) (rescaledPlateauWeight_support hP hB c)
  have hm:=mul_le_mul_of_nonneg_left
    (ballWilsonAction_mono U (doubleSite c) (by linarith : 2*P+2*B+8+1≤2*P+2*B+64))
    (by norm_num : (0:ℝ)≤4)
  exact h.trans hm

/-- Actual cutoff force, with constants before all volumes, centers and fields. -/
theorem plateau_force_le_local_reserve {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {P B : ℝ} (hP : 0≤P) (hB : 0<B) (c : Site 4 n) :
    weightedForceEnergy U (rescaledPlateauWeight n P B c)≤3072*
      ((∑p : Plaquette 4 (doubleIndex n),rectanglePull (plateauPlaquetteWeight n P B c) p*
        potential (holonomy (fun i=>U (linkAt p i))))-
          weightedCoherentAction U (plateauPlaquetteWeight n P B c))+
      (1572864/B^2)*ballWilsonAction U (doubleSite c) (2*P+2*B+64) := by
  have h1:=plateau_force_le_coherent_reserve U (P:=P) hB c
  have h2:=mul_le_mul_of_nonneg_left (plateau_forceBoundaryAction_le U hP hB c)
    (div_nonneg (by norm_num : (0:ℝ)≤393216) (sq_nonneg B))
  have he : (393216/B^2)*(4*ballWilsonAction U (doubleSite c) (2*P+2*B+64))=
      (1572864/B^2)*ballWilsonAction U (doubleSite c) (2*P+2*B+64) := by ring
  rw [he] at h2
  exact h1.trans (add_le_add le_rfl h2)

open WilsonCovariantEnergy

lemma localPlaneSum_le_ball {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ)
    (z c : Site 4 n) (R : ℝ)
    (hsupport : ∀x : Site 4 n,w (x-z)≠0 → dist ((x,0) : Link 4 n) (c,0)≤R) :
    (∑a : Plane 4,localPlaneAction U w z a.1.1 a.1.2)≤ballWilsonAction U c R := by
  unfold localPlaneAction
  change (∑a : Plane 4,∑x : Site 4 n,
    if w (x-z)=0 then 0 else potential (faceAlong U x a.1.1 a.1.2))≤_
  have he (p : Plaquette 4 n) :
      (if w (p.1-z)=0 then 0 else potential (faceAlong U p.1 p.2.1.1 p.2.1.2))=
      (if w (p.1-z)=0 then 0 else potential (holonomy (fun i=>U (linkAt p i)))) := by
    rw [faceAlong_eq_holonomy U p]
  rw [sum_plane_sites (fun p : Plaquette 4 n=>
    if w (p.1-z)=0 then 0 else potential (faceAlong U p.1 p.2.1.1 p.2.1.2))]
  simp_rw [he]
  apply sum_le_sum
  intro p _
  by_cases hz : w (p.1-z)=0
  · rw [ite_eq_left hz]
    exact ballActionTerm_nonneg U c R p
  · rw [ite_eq_right hz]
    exact le_of_eq (by unfold ballActionTerm;rw [ite_eq_left (hsupport p.1 hz)])

lemma plateau_localPlaneSum_le_ball {n : ℕ} (U : Link 4 n → SU2)
    {P B : ℝ} (hP : 0≤P) (hB : 0<B) (z c : Site 4 n)
    (hzc : dist ((z,0) : Link 4 n) (c,0)≤1) :
    (∑a : Plane 4,localPlaneAction U (plateauWindow n P B) z a.1.1 a.1.2)≤
      ballWilsonAction U c (P+B+1) := by
  apply localPlaneSum_le_ball
  intro x hx
  have hpos : 0<plateauWindow n P B (x-z) :=
    lt_of_le_of_ne (plateauWindow_nonneg _ _ _ _) (Ne.symm hx)
  have hdist:=plateauWindow_support_dist hP hB x z hpos
  exact (dist_triangle _ ((z,0) : Link 4 n) _).trans (by linarith only [hdist,hzc])

lemma step_center_dist_le {n : ℕ} (c : Site 4 n) (δ : Fin 4) :
    dist ((c+step δ,0) : Link 4 n) (c,0)≤1 ∧
    dist ((c-step δ,0) : Link 4 n) (c,0)≤1 := by
  constructor
  · exact step_base_dist_le c δ 0 0
  · have h:=step_base_dist_le (c-step δ) δ (0 : Fin 4) 0
    rw [sub_add_cancel,dist_comm] at h
    exact h

lemma plateau_cutoffOuterAction_le_ball {n : ℕ} (U : Link 4 n → SU2)
    {P B : ℝ} (hP : 0≤P) (hB : 0<B) (c : Site 4 n) :
    cutoffOuterAction U (plateauWindow n P B) c≤16*ballWilsonAction U c (P+B+1) := by
  have hsum (z : Site 4 n) (hz : dist ((z,0) : Link 4 n) (c,0)≤1) :
      (∑i : Fin 6,localPlaneAction U (plateauWindow n P B) z (planeAxes i).1 (planeAxes i).2)≤
      ballWilsonAction U c (P+B+1) := by
    have h:=plateau_localPlaneSum_le_ball U hP hB z c hz
    exact (sum_planeAxes_value (fun a=>localPlaneAction U (plateauWindow n P B) z a.1.1 a.1.2)).trans_le h
  have h0:=hsum c (by simp)
  have hμ (μ : Fin 4) :
      (∑i : Fin 6,(2*localPlaneAction U (plateauWindow n P B) c (planeAxes i).1 (planeAxes i).2+
        localPlaneAction U (plateauWindow n P B) (c-step μ) (planeAxes i).1 (planeAxes i).2+
        localPlaneAction U (plateauWindow n P B) (c+step μ) (planeAxes i).1 (planeAxes i).2))≤
      4*ballWilsonAction U c (P+B+1) := by
    have hm:=hsum (c-step μ) (step_center_dist_le c μ).2
    have hp:=hsum (c+step μ) (step_center_dist_le c μ).1
    simp only [sum_add_distrib,←mul_sum]
    linarith only [h0,hm,hp]
  have h:=sum_le_sum (fun μ (_ : μ∈(univ : Finset (Fin 4)))=>hμ μ)
  norm_num only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  change cutoffOuterAction U (plateauWindow n P B) c≤16*ballWilsonAction U c (P+B+1)
  change cutoffOuterAction U (plateauWindow n P B) c≤4*(4*ballWilsonAction U c (P+B+1)) at h
  linarith only [h]

lemma plateau_cutoffBoundary_le_ball {n : ℕ} (U : Link 4 n → SU2)
    {P B : ℝ} (hP : 0≤P) (hB : 0<B) (c : Site 4 n) :
    boundaryEnergy U (plateauWindow n P B) c (curvature U)≤
      (32/B^2)*ballWilsonAction U c (P+B+1) := by
  have h1:=boundaryEnergy_le_slope U (plateauWindow n P B) c (curvature U)
    (div_nonneg (by norm_num : (0:ℝ)≤1) hB.le)
    (fun x μ=>by
      have h:=plateauWindow_step_abs (P:=P) hB (x-c) μ
      have he : x-c+step μ=x+step μ-c := by abel
      simpa only [he] using h)
  have h2:=boundaryFieldMass_curvature_le U (plateauWindow n P B) c
  have h3:=plateau_cutoffOuterAction_le_ball U hP hB c
  have hm:=mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3
    (by norm_num : (0:ℝ)≤2))) (sq_nonneg (1/B))
  refine h1.trans (hm.trans_eq ?_)
  ring

lemma rescaled_plateau_localPlaneAction_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {P B : ℝ} (hP : 0≤P) (hB : 0<B) (c : Site 4 n) (z : Site 4 (doubleIndex n))
    (hz : dist ((z,0) : Link 4 (doubleIndex n)) (doubleSite c,0)≤1)
    (μ ν : Fin 4) (hμν : μ<ν) :
    localPlaneAction U (plateauWindow (doubleIndex n) (2*P+B/2+8) ((3/2)*B)) z μ ν≤
      ballWilsonAction U (doubleSite c) (2*P+2*B+64) := by
  let w:=plateauWindow (doubleIndex n) (2*P+B/2+8) ((3/2)*B)
  have hsingle : localPlaneAction U w z μ ν≤∑a : Plane 4,localPlaneAction U w z a.1.1 a.1.2 :=
    single_le_sum (s:=(univ : Finset (Plane 4)))
      (f:=fun a : Plane 4=>localPlaneAction U w z a.1.1 a.1.2) (a:=(⟨(μ,ν),hμν⟩ : Plane 4))
      (fun a _=>localPlaneAction_nonneg U w z a.1.1 a.1.2) (mem_univ _)
  have hsum:=plateau_localPlaneSum_le_ball U (by positivity : 0≤2*P+B/2+8)
    (mul_pos (by norm_num : (0:ℝ)<3/2) hB) z (doubleSite c) hz
  have hm:=ballWilsonAction_mono U (doubleSite c)
    (by linarith : 2*P+B/2+8+(3/2)*B+1≤2*P+2*B+64)
  exact hsingle.trans (hsum.trans hm)

lemma cutoffForceEnergy_eq_weighted {n : ℕ} (U : Link 4 n → SU2) (w : Site 4 n → ℝ) (c : Site 4 n) :
    cutoffForceEnergy U w c=weightedForceEnergy U (fun x=>(w (x-c))^2) := by
  simp only [cutoffForceEnergy,weightedForceEnergy,Fintype.sum_prod_type]
  rw [sum_comm]

lemma plateau_moments_le_local_reserve {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {P B : ℝ} (hP : 0≤P) (hB : 0<B) (hBL : B≤(doubleIndex n+3:ℝ)) (c : Site 4 n)
    {δ : ℝ} (hδ : 0≤δ) (hδsmall : δ≤1/(2:ℝ)^40)
    (hlocal : ballWilsonAction U (doubleSite c) (2*P+2*B+64)≤δ) :
    cutoffCubic U (plateauWindow (doubleIndex n) (2*P+B/2+8) ((3/2)*B)) (doubleSite c)≤
      4194304*Real.sqrt δ*
        ((∑p : Plaquette 4 (doubleIndex n),rectanglePull (plateauPlaquetteWeight n P B c) p*
          potential (holonomy (fun i=>U (linkAt p i))))-
            weightedCoherentAction U (plateauPlaquetteWeight n P B c))+
      (4294967296*Real.sqrt δ/B^2)*ballWilsonAction U (doubleSite c) (2*P+2*B+64) := by
  let w:=plateauWindow (doubleIndex n) (2*P+B/2+8) ((3/2)*B)
  let A:=ballWilsonAction U (doubleSite c) (2*P+2*B+64)
  let D:=(∑p : Plaquette 4 (doubleIndex n),rectanglePull (plateauPlaquetteWeight n P B c) p*
    potential (holonomy (fun i=>U (linkAt p i))))-weightedCoherentAction U (plateauPlaquetteWeight n P B c)
  let y:=A/B^2
  let x:=Real.sqrt δ
  let F:=cutoffForceEnergy U w (doubleSite c)
  let E:=boundaryEnergy U w (doubleSite c) (curvature U)
  let M:=formEnergy (cutoffForm w (doubleSite c) (curvature U))/(doubleIndex n+3:ℝ)^2
  have hplane (z : Site 4 (doubleIndex n)) (hz : dist ((z,0) : Link 4 (doubleIndex n)) (doubleSite c,0)≤1)
      (μ ν : Fin 4) (hμν : μ<ν) : localPlaneAction U w z μ ν≤δ :=
    (rescaled_plateau_localPlaneAction_le U hP hB c z hz μ ν hμν).trans hlocal
  have hc:=(wilson_cutoff_moments U w (doubleSite c) hδ hδsmall
    (fun μ ν hμν=>hplane _ (by simp) μ ν hμν)
    (fun a μ ν hμν=>hplane _ (step_center_dist_le (doubleSite c) a).1 μ ν hμν)
    (fun a μ ν hμν=>hplane _ (step_center_dist_le (doubleSite c) a).2 μ ν hμν)).1
  have hF : F≤3072*D+1572864*y := by
    change cutoffForceEnergy U w (doubleSite c)≤_
    rw [cutoffForceEnergy_eq_weighted]
    change weightedForceEnergy U (rescaledPlateauWeight n P B c)≤_
    have h:=plateau_force_le_local_reserve U hP hB c
    convert h using 1 <;> dsimp only [D,A,y] <;> ring
  have houter:=plateau_cutoffOuterAction_le_ball U (by positivity : 0≤2*P+B/2+8)
    (mul_pos (by norm_num : (0:ℝ)<3/2) hB) (doubleSite c)
  have hmBall:=ballWilsonAction_mono U (doubleSite c)
    (by linarith : 2*P+B/2+8+(3/2)*B+1≤2*P+2*B+64)
  have houterA : cutoffOuterAction U w (doubleSite c)≤16*A :=
    houter.trans (mul_le_mul_of_nonneg_left hmBall (by norm_num))
  have hE : E≤32*y := by
    have he:=plateau_cutoffBoundary_le_ball U (by positivity : 0≤2*P+B/2+8)
      (mul_pos (by norm_num : (0:ℝ)<3/2) hB) (doubleSite c)
    have hb : B^2≤((3/2)*B)^2 := by nlinarith only [sq_nonneg B]
    have hfrac : (32:ℝ)/((3/2)*B)^2≤32/B^2 :=
      div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hB) hb
    have hmult:=mul_le_mul hfrac hmBall
      (ballWilsonAction_nonneg U _ _) (div_nonneg (by norm_num) (sq_nonneg B))
    have hout:=he.trans hmult
    simpa only [E,w,y,mul_div_assoc,div_mul_eq_mul_div] using hout
  have hM : M≤32*y := by
    have hm:=cutoff_form_mass_le_outer_action U w
      (fun z=>by rw [abs_of_nonneg (plateauWindow_nonneg _ _ _ _)];exact plateauWindow_le_one _ _ _ _) (doubleSite c)
    have hm1 : formEnergy (cutoffForm w (doubleSite c) (curvature U))≤32*A := by
      have h:=hm.trans (mul_le_mul_of_nonneg_left houterA (by norm_num : (0:ℝ)≤2))
      linarith only [h]
    have hBL2 : B^2≤(doubleIndex n+3:ℝ)^2 := (sq_le_sq₀ hB.le (by positivity)).mpr hBL
    have hfrac : (1:ℝ)/(doubleIndex n+3:ℝ)^2≤1/B^2 :=
      div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hB) hBL2
    have hmult:=mul_le_mul hm1 hfrac (div_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num : (0:ℝ)≤32) (ballWilsonAction_nonneg U _ _))
    simpa only [M,y,mul_one_div,mul_div_assoc] using hmult
  have hnD : 0≤D := weightedCoherentReserve_nonneg U (fun _=>sq_nonneg _)
  have hnx : 0≤x := Real.sqrt_nonneg _
  have hny : 0≤y := div_nonneg (ballWilsonAction_nonneg U _ _) (sq_nonneg _)
  have hFx:=mul_le_mul_of_nonneg_left hF hnx
  have hEx:=mul_le_mul_of_nonneg_left hE hnx
  have hMx:=mul_le_mul_of_nonneg_left hM hnx
  have hxD : 0≤x*D := mul_nonneg hnx hnD
  have hxy : 0≤x*y := mul_nonneg hnx hny
  have hc' : cutoffCubic U w (doubleSite c)≤1024*x*F+8388608*x*E+33554432*x*M := by
    simpa only [w,F,E,M,x,mul_div_assoc] using hc
  have hfin : cutoffCubic U w (doubleSite c)≤4194304*x*D+4294967296*x*y := by
    nlinarith only [hc',hFx,hEx,hMx,hxD,hxy]
  convert hfin using 1 <;> dsimp only [w,x,D,y,A] <;> ring

lemma plateauWindow_eq_one_of_dist {n : ℕ} {P B : ℝ} (hB : 0<B) (x c : Site 4 n)
    (hx : dist ((x,0) : Link 4 n) (c,0)≤P) : plateauWindow n P B (x-c)=1 := by
  apply plateauWindow_eq_one hB
  intro μ
  have hd:=dist_le_pi_dist (position ((x,0) : Link 4 n)) (position ((c,0) : Link 4 n)) μ
  change dist (coordinateCircle n (x μ)) (coordinateCircle n (c μ))≤
    dist ((x,0) : Link 4 n) (c,0) at hd
  rw [dist_eq_norm,←map_sub] at hd
  exact hd.trans hx

lemma ball_action_le_plateau {n : ℕ} (U : Link 4 n → SU2) {P B : ℝ} (hB : 0<B) (c : Site 4 n) :
    ballWilsonAction U c P≤weightedWilsonAction U (plateauPlaquetteWeight n P B c) := by
  apply sum_le_sum
  intro p _
  unfold ballActionTerm
  split_ifs with hp
  · rw [plateauPlaquetteWeight,plateauWindow_eq_one_of_dist hB p.1 c hp,one_pow,one_mul]
  · exact mul_nonneg (sq_nonneg _) (potential_bounds _).1

lemma plateau_rectangle_action_le_ball {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {P B : ℝ} (hP : 0≤P) (hB : 0<B) (c : Site 4 n) :
    weightedWilsonAction U (rectanglePull (plateauPlaquetteWeight n P B c))≤
      ballWilsonAction U (doubleSite c) (2*P+2*B+64) := by
  let w:=plateauPlaquetteWeight n P B c
  have hw0 : ∀p,0≤w p := fun _=>sq_nonneg _
  have hw1 : ∀p,w p≤1 := by
    intro p
    have hn:=plateauWindow_nonneg n P B (p.1-c)
    have h1:=plateauWindow_le_one n P B (p.1-c)
    dsimp only [w,plateauPlaquetteWeight]
    nlinarith only [hn,h1]
  apply sum_le_sum
  intro q _
  by_cases hdist : dist ((q.1,0) : Link 4 (doubleIndex n)) (doubleSite c,0)≤2*P+2*B+64
  · unfold ballActionTerm
    rw [ite_eq_left hdist]
    have h:=(rectanglePull_bounds hw0 hw1 q).2
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h (potential_bounds _).1
  · have hz : rectanglePull w q=0 := by
      apply le_antisymm _ (rectanglePull_nonneg hw0 q)
      by_contra hn
      have hpos : 0<rectanglePull w q := lt_of_not_ge hn
      have hC : 0<polarCubicPull w q := by
        have he:=neighborhoodPull_nonneg (pathLinkPull_nonneg (linkShare_nonneg hw0)) q
        unfold polarCubicPull
        linarith only [hpos,he]
      obtain ⟨p,hp,hq⟩:=polarCubicPull_locality hw0 q hC
      have hphi : 0<plateauWindow n P B (p.1-c) := by
        have hn:=plateauWindow_nonneg n P B (p.1-c)
        change 0<(plateauWindow n P B (p.1-c))^2 at hp
        nlinarith only [hn,hp]
      have hpc:=plateauWindow_support_dist hP hB p.1 c hphi
      have hdouble:=dist_blockEdge_zero ((p.1,0) : Link 4 n) (c,0)
      have hscaled : dist ((doubleSite p.1,0) : Link 4 (doubleIndex n)) (doubleSite c,0)≤2*(P+B) := by
        simp only [blockEdge_zero] at hdouble
        rw [hdouble]
        exact mul_le_mul_of_nonneg_left hpc (by norm_num)
      have hq' : dist ((q.1,0) : Link 4 (doubleIndex n)) (doubleSite p.1,0)≤6 := hq
      have ht:=dist_triangle ((q.1,0) : Link 4 (doubleIndex n)) (doubleSite p.1,0) (doubleSite c,0)
      exact hdist (by linarith only [hq',hscaled,ht])
    change rectanglePull w q*potential (holonomy (fun i=>U (linkAt q i)))≤_
    rw [hz,zero_mul]
    exact ballActionTerm_nonneg U (doubleSite c) _ q

lemma plateau_polar_error_le_cutoff {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {P B : ℝ} (hB : 0<B) (c : Site 4 n) :
    weightedWilsonAction (SU2WilsonAveragedJets.block U) (plateauPlaquetteWeight n P B c)-
      weightedCoherentAction U (plateauPlaquetteWeight n P B c)≤
    1099511627776*cutoffCubic U (plateauWindow (doubleIndex n) (2*P+B/2+8) ((3/2)*B)) (doubleSite c) := by
  let w:=plateauPlaquetteWeight n P B c
  have hp:=weighted_polar_error_cubic U (w:=w) (fun _=>sq_nonneg _)
  have he : (∑p : Plaquette 4 n,w p*(potential (holonomy (fun i=>SU2WilsonAveragedJets.block U (linkAt p i)))-
      (1/2:ℝ)*‖coherentChord U p‖^2))=
      weightedWilsonAction (SU2WilsonAveragedJets.block U) w-weightedCoherentAction U w := by
    simp only [mul_sub,sum_sub_distrib,weightedWilsonAction,weightedCoherentAction]
    congr 1
    simp only [mul_assoc,mul_comm,←mul_sum]
  rw [he] at hp
  have hq (q : Plaquette 4 (doubleIndex n)):=mul_le_mul_of_nonneg_right
    (polarCubicPull_plateau_le (P:=P) hB c q)
    (potentialCubic_nonneg (potential_bounds (holonomy (fun i=>U (linkAt q i)))).1)
  have hs:=sum_le_sum (fun q (_ : q∈(univ : Finset (Plaquette 4 (doubleIndex n))))=>hq q)
  rw [cutoffCubic_eq_plaquettes]
  have hh:=hp.trans hs
  simpa only [w,rescaledPlateauWeight,mul_assoc,←mul_sum] using hh

/-- Spatially local hard descent retains the leading coefficient one and a positive reserve. -/
theorem plateau_hard_descent {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {P B : ℝ} (hP : 0≤P) (hB : 0<B) (hBL : B≤(doubleIndex n+3:ℝ)) (c : Site 4 n)
    {δ : ℝ} (hδ : 0≤δ) (hδsmall : δ≤1/(2:ℝ)^200)
    (hlocal : ballWilsonAction U (doubleSite c) (2*P+2*B+64)≤δ) :
    weightedWilsonAction (SU2WilsonAveragedJets.block U) (plateauPlaquetteWeight n P B c)+
        (1/2:ℝ)*weightedCoherentReserve U (plateauPlaquetteWeight n P B c)≤
      weightedWilsonAction U (rectanglePull (plateauPlaquetteWeight n P B c))+
        ((2:ℝ)^72*Real.sqrt δ/B^2)*ballWilsonAction U (doubleSite c) (2*P+2*B+64) := by
  let w:=plateauPlaquetteWeight n P B c
  let A:=ballWilsonAction U (doubleSite c) (2*P+2*B+64)
  let D:=weightedCoherentReserve U w
  have hp:=plateau_polar_error_le_cutoff U (P:=P) hB c
  have hc:=plateau_moments_le_local_reserve U hP hB hBL c hδ (hδsmall.trans (by norm_num)) hlocal
  have hm:=mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤1099511627776)
  have he : weightedWilsonAction (SU2WilsonAveragedJets.block U) w-weightedCoherentAction U w≤
      (2:ℝ)^62*Real.sqrt δ*D+((2:ℝ)^72*Real.sqrt δ/B^2)*A := by
    have h:=hp.trans hm
    change weightedWilsonAction (SU2WilsonAveragedJets.block U) w-weightedCoherentAction U w≤
      1099511627776*(4194304*Real.sqrt δ*D+(4294967296*Real.sqrt δ/B^2)*A) at h
    exact h.trans_eq (by ring)
  have hsqrt : Real.sqrt δ≤1/(2:ℝ)^100 :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith only [hδsmall])
  have hx : (2:ℝ)^62*Real.sqrt δ≤1/2 := by nlinarith only [hsqrt]
  have hnD : 0≤D := weightedCoherentReserve_nonneg U (fun _=>sq_nonneg _)
  have hpaid:=mul_le_mul_of_nonneg_right hx hnD
  have hD : D=weightedWilsonAction U (rectanglePull w)-weightedCoherentAction U w := rfl
  change weightedWilsonAction (SU2WilsonAveragedJets.block U) w+(1/2:ℝ)*D≤
    weightedWilsonAction U (rectanglePull w)+((2:ℝ)^72*Real.sqrt δ/B^2)*A
  nlinarith only [he,hpaid,hD]

/-- Actual Wilson action on a coarse ball is paid by a bounded fine enlargement. -/
theorem local_hard_descent {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {P B : ℝ} (hP : 0≤P) (hB : 0<B) (hBL : B≤(doubleIndex n+3:ℝ)) (c : Site 4 n)
    {δ : ℝ} (hδ : 0≤δ) (hδsmall : δ≤1/(2:ℝ)^200)
    (hlocal : ballWilsonAction U (doubleSite c) (2*P+2*B+64)≤δ) :
    ballWilsonAction (SU2WilsonAveragedJets.block U) c P+
        (1/2:ℝ)*weightedCoherentReserve U (plateauPlaquetteWeight n P B c)≤
      (1+(2:ℝ)^72*Real.sqrt δ/B^2)*ballWilsonAction U (doubleSite c) (2*P+2*B+64) := by
  have h1:=ball_action_le_plateau (SU2WilsonAveragedJets.block U) (P:=P) hB c
  have h2:=plateau_hard_descent U hP hB hBL c hδ hδsmall hlocal
  have h3:=plateau_rectangle_action_le_ball U hP hB c
  nlinarith only [h1,h2,h3]

open WilsonWeightedAction

lemma rectanglePull_stencil_bound {n : ℕ} {w : Plaquette 4 n → ℝ}
    (q : Plaquette 4 (doubleIndex n)) {c : ℝ}
    (hlocal : ∀p : Plaquette 4 n,
      dist (linkAt q 0) ((doubleSite p.1,0) : Link 4 (doubleIndex n))≤2 → w p≤c) :
    rectanglePull w q≤c := by
  let v : Plaquette 4 n → ℝ:=fun p=>max 0 (w p-c)
  have hv : ∀p,0≤v p := fun _=>le_max_left _ _
  have hz : rectanglePull v q=0 := by
    apply le_antisymm _ (rectanglePull_nonneg hv q)
    by_contra hn
    obtain ⟨p,b,i,hp,he⟩:=rectanglePull_pos_parent hv q (lt_of_not_ge hn)
    have hd : dist (linkAt q 0) ((doubleSite p.1,0) : Link 4 (doubleIndex n))≤2 := by
      have h:=rectangleSource_anchor_dist_le p b i
      have heq : dist (linkAt q 0) ((doubleSite p.1,0) : Link 4 (doubleIndex n))=
          dist (((rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i).1,p.2.1.1) : Link 4 (doubleIndex n))
            (blockEdge (p.1,p.2.1.1) 0) := by
        rw [←he]
        simp only [blockEdge_zero]
        rfl
      rw [heq]
      exact h
    have he : v p=0 := max_eq_left (sub_nonpos.mpr (hlocal p hd))
    rw [he] at hp
    exact (lt_irrefl _ hp).elim
  have hm:=rectanglePull_mono (w:=w) (v:=fun p=>c+v p)
    (fun p=>by have h:=le_max_right (0:ℝ) (w p-c);change w p≤c+max 0 (w p-c);linarith only [h]) q
  simp only [rectanglePull_add,hz,add_zero] at hm
  have he : (fun _ : Plaquette 4 n=>c)=(fun _ : Plaquette 4 n=>c*1) := by funext _;ring
  rw [he,rectanglePull_smul] at hm
  simpa only [rectanglePull_one,mul_one] using hm

lemma rectanglePull_plateau_le {n : ℕ} {P B : ℝ} (hB : 0<B) (c : Site 4 n)
    (q : Plaquette 4 (doubleIndex n)) :
    rectanglePull (plateauPlaquetteWeight n P B c) q≤rescaledPlateauWeight n P B c q.1 := by
  apply rectanglePull_stencil_bound q
  intro p hp
  have hn : dist ((q.1,0) : Link 4 (doubleIndex n)) (doubleSite p.1,0)≤8 := by
    have he : dist ((q.1,0) : Link 4 (doubleIndex n)) (doubleSite p.1,0)=
        dist (linkAt q 0) ((doubleSite p.1,0) : Link 4 (doubleIndex n)) := rfl
    rw [he]
    exact hp.trans (by norm_num)
  have h:=WilsonLatticeWindows.plateauWindow_scale_lower_centered (P:=P) (M:=8) hB q.1 p.1 c hn
  exact (sq_le_sq₀ (WilsonLatticeWindows.plateauWindow_nonneg _ _ _ _)
    (WilsonLatticeWindows.plateauWindow_nonneg _ _ _ _)).mpr h

lemma rectangleAction_le_rescaled_plateau {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {P B : ℝ} (hB : 0<B) (c : Site 4 n) :
    weightedWilsonAction U (rectanglePull (plateauPlaquetteWeight n P B c))≤
      weightedWilsonAction U (fun p=>rescaledPlateauWeight n P B c p.1) := by
  apply sum_le_sum
  intro p _
  exact mul_le_mul_of_nonneg_right (rectanglePull_plateau_le hB c p) (potential_bounds _).1

/-- Full weighted derivative at the finer field, including every contact of the squared cutoff. -/
theorem rescaled_plateau_full_force_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {P B : ℝ} (hP : 0≤P) (hB : 0<B) (c : Site 4 n) :
    weightedPlaquetteForceEnergy U (rescaledPlateauWeight n P B c)≤
      6144*weightedCoherentReserve U (plateauPlaquetteWeight n P B c)+
        ((2:ℝ)^22/B^2)*ballWilsonAction U (doubleSite c) (2*P+2*B+64) := by
  let w:=WilsonLatticeWindows.plateauWindow (doubleIndex n) (2*P+B/2+8) ((3/2)*B)
  let D:=weightedCoherentReserve U (plateauPlaquetteWeight n P B c)
  let A:=ballWilsonAction U (doubleSite c) (2*P+2*B+64)
  let y:=A/B^2
  have hw : ∀x,|w x|≤1 := by
    intro x
    rw [abs_of_nonneg (WilsonLatticeWindows.plateauWindow_nonneg _ _ _ _)]
    exact WilsonLatticeWindows.plateauWindow_le_one _ _ _ _
  have hE : weightedPlaquetteForceEnergy U (rescaledPlateauWeight n P B c)≤
      2*cutoffForceEnergy U w (doubleSite c)+288*boundaryEnergy U w (doubleSite c) (curvature U) :=
    squared_cutoff_weighted_force_le U w hw (doubleSite c)
  have hF : cutoffForceEnergy U w (doubleSite c)≤3072*D+1572864*y := by
    rw [cutoffForceEnergy_eq_weighted]
    change weightedForceEnergy U (rescaledPlateauWeight n P B c)≤_
    have h:=plateau_force_le_local_reserve U hP hB c
    convert h using 1 <;> dsimp only [D,A,y,weightedCoherentReserve] <;> ring
  have hB0:=plateau_cutoffBoundary_le_ball U (by positivity : 0≤2*P+B/2+8)
    (mul_pos (by norm_num : (0:ℝ)<3/2) hB) (doubleSite c)
  have hBall:=ballWilsonAction_mono U (doubleSite c)
    (by linarith : 2*P+B/2+8+(3/2)*B+1≤2*P+2*B+64)
  have hfrac : (32:ℝ)/((3/2)*B)^2≤32/B^2 :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hB) (by nlinarith only [sq_nonneg B])
  have hBB:=mul_le_mul hfrac hBall (ballWilsonAction_nonneg U _ _)
    (div_nonneg (by norm_num) (sq_nonneg B))
  have hB1 : boundaryEnergy U w (doubleSite c) (curvature U)≤32*y := by
    have h:=hB0.trans hBB
    simpa only [w,y,A,mul_div_assoc,div_mul_eq_mul_div] using h
  have hny : 0≤y := div_nonneg (ballWilsonAction_nonneg U _ _) (sq_nonneg B)
  have he : ((2:ℝ)^22/B^2)*A=4194304*y := by dsimp only [y];ring
  change weightedPlaquetteForceEnergy U (rescaledPlateauWeight n P B c)≤6144*D+((2:ℝ)^22/B^2)*A
  rw [he]
  nlinarith only [hE,hF,hB1,hny]

/-- The actual hard step pays the complete finer weighted-force correction. -/
theorem plateau_hard_forceCorrected_descent {K : ℝ} (hK : 24576≤K)
    {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {P B : ℝ} (hP : 0≤P) (hB : 0<B) (hBL : B≤(doubleIndex n+3:ℝ)) (c : Site 4 n)
    {δ : ℝ} (hδ : 0≤δ) (hδsmall : δ≤1/(2:ℝ)^200)
    (hlocal : ballWilsonAction U (doubleSite c) (2*P+2*B+64)≤δ) :
    weightedWilsonAction (SU2WilsonAveragedJets.block U) (plateauPlaquetteWeight n P B c)+
        (1/4:ℝ)*weightedCoherentReserve U (plateauPlaquetteWeight n P B c)≤
      forceCorrectedAction U (rescaledPlateauWeight n P B c) (1/K)+
        (((2:ℝ)^72*Real.sqrt δ+(2:ℝ)^22/K)/B^2)*
          ballWilsonAction U (doubleSite c) (2*P+2*B+64) := by
  let w:=plateauPlaquetteWeight n P B c
  let af:=rescaledPlateauWeight n P B c
  let A:=ballWilsonAction U (doubleSite c) (2*P+2*B+64)
  let D:=weightedCoherentReserve U w
  let y:=A/B^2
  let E:=weightedPlaquetteForceEnergy U af
  have hKpos : 0<K := by linarith only [hK]
  have hh:=plateau_hard_descent U hP hB hBL c hδ hδsmall hlocal
  have hh' : weightedWilsonAction (SU2WilsonAveragedJets.block U) w+(1/2:ℝ)*D≤
      weightedWilsonAction U (rectanglePull w)+(2:ℝ)^72*Real.sqrt δ*y := by
    change weightedWilsonAction (SU2WilsonAveragedJets.block U) w+(1/2:ℝ)*D≤
      weightedWilsonAction U (rectanglePull w)+((2:ℝ)^72*Real.sqrt δ/B^2)*A at hh
    have he : ((2:ℝ)^72*Real.sqrt δ/B^2)*A=(2:ℝ)^72*Real.sqrt δ*y := by dsimp only [y];ring
    rw [he] at hh
    exact hh
  have hr:=rectangleAction_le_rescaled_plateau U (P:=P) hB c
  change weightedWilsonAction U (rectanglePull w)≤weightedWilsonAction U (fun p=>af p.1) at hr
  have hf0:=rescaled_plateau_full_force_le U hP hB c
  have hf1:=div_le_div_of_nonneg_right hf0 hKpos.le
  have hf : E/K≤(6144/K)*D+((2:ℝ)^22/K)*y := by
    exact hf1.trans_eq (by dsimp only [E,D,A,y,w,af];ring)
  have hcoef : (6144:ℝ)/K≤1/4 := (div_le_iff₀ hKpos).mpr (by nlinarith only [hK])
  have hnD : 0≤D := weightedCoherentReserve_nonneg U (fun _=>sq_nonneg _)
  have hpaid:=mul_le_mul_of_nonneg_right hcoef hnD
  have hfp : E/K≤(1/4:ℝ)*D+((2:ℝ)^22/K)*y := by nlinarith only [hf,hpaid]
  have hLf : forceCorrectedAction U af (1/K)=weightedWilsonAction U (fun p=>af p.1)-E/K := by
    unfold forceCorrectedAction
    dsimp only [E]
    ring
  have he : (((2:ℝ)^72*Real.sqrt δ+(2:ℝ)^22/K)/B^2)*A=
      ((2:ℝ)^72*Real.sqrt δ+(2:ℝ)^22/K)*y := by dsimp only [y];ring
  change weightedWilsonAction (SU2WilsonAveragedJets.block U) w+(1/4:ℝ)*D≤forceCorrectedAction U af (1/K)+
    (((2:ℝ)^72*Real.sqrt δ+(2:ℝ)^22/K)/B^2)*A
  rw [he,hLf]
  nlinarith only [hh',hr,hfp]


/-- Actual local two-field comparison for a positive force-corrected action.
The kernel is unchanged; the present error is the literal local chord energy. -/
theorem local_forceCorrected_chord_comparison {K : ℝ} (hK : 24576≤K)
    {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (V : Link 4 n → SU2)
    {P B : ℝ} (hP : 0≤P) (hB : 0<B) (hBL : B≤(doubleIndex n+3:ℝ)) (c : Site 4 n)
    {δ : ℝ} (hδ : 0≤δ) (hδsmall : δ≤1/(2:ℝ)^200)
    (hlocal : ballWilsonAction U (doubleSite c) (2*P+2*B+64)≤δ) :
    forceCorrectedAction V (fun x=>(WilsonLatticeWindows.plateauWindow n P B (x-c))^2) (1/K)+
        (1/4:ℝ)*weightedCoherentReserve U (plateauPlaquetteWeight n P B c)≤
      forceCorrectedAction U (rescaledPlateauWeight n P B c) (1/K)+
        (((2:ℝ)^72*Real.sqrt δ+(2:ℝ)^22/K)/B^2)*
          ballWilsonAction U (doubleSite c) (2*P+2*B+64)+
        (K/4+12)*weightedChordEnergy (fun x=>(WilsonLatticeWindows.plateauWindow n P B (x-c))^2)
          (SU2WilsonAveragedJets.block U) V := by
  have hKpos : 0<K:=by linarith only [hK]
  have ht:=forceCorrectedAction_comparison V (SU2WilsonAveragedJets.block U)
    (fun x=>(WilsonLatticeWindows.plateauWindow n P B (x-c))^2)
    (fun _=>sq_nonneg _) (fun x=>by
      have hn:=WilsonLatticeWindows.plateauWindow_nonneg n P B (x-c)
      have h1:=WilsonLatticeWindows.plateauWindow_le_one n P B (x-c)
      nlinarith only [hn,h1]) hKpos
  have hd:=plateau_hard_forceCorrected_descent hK U hP hB hBL c hδ hδsmall hlocal
  change forceCorrectedAction V _ _≤weightedWilsonAction (SU2WilsonAveragedJets.block U)
    (plateauPlaquetteWeight n P B c)+_ at ht
  linarith only [ht,hd]

open WilsonBlockGauge

lemma relativeLink_neighborhood_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (l : Link 4 (doubleIndex n)) :
    relativeLink U l≤64*∑p∈linkNeighborhood l,potential (holonomy (fun i=>U (linkAt p i))) := by
  have h:=gaugeFix_relative_local_le length length_conjugate U l
  simp_rw [length_sq_potential] at h
  rw [←mul_sum] at h
  change 4*relativeLink U l≤_ at h
  linarith only [h]

lemma neighborhood_action_le_ball {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (l : Link 4 (doubleIndex n)) (c : Site 4 (doubleIndex n)) (R : ℝ)
    (hlocal : ∀q∈linkNeighborhood l,dist ((q.1,0) : Link 4 (doubleIndex n)) (c,0)≤R) :
    (∑q∈linkNeighborhood l,potential (holonomy (fun i=>U (linkAt q i))))≤ballWilsonAction U c R := by
  have hs : (∑q∈linkNeighborhood l,potential (holonomy (fun i=>U (linkAt q i))))=
      ∑q∈linkNeighborhood l,ballActionTerm U c R q := by
    apply sum_congr rfl
    intro q hq
    unfold ballActionTerm
    rw [ite_eq_left (hlocal q hq)]
  rw [hs]
  exact sum_le_sum_of_subset_of_nonneg (s:=linkNeighborhood l) (t:=univ) (subset_univ _)
    (fun q _ _=>ballActionTerm_nonneg U c R q)

lemma path_neighborhood_in_plateau_ball {n : ℕ} {P B : ℝ} (hP : 0≤P) (hB : 0<B)
    (c : Site 4 n) (p : Plaquette 4 n)
    (hp : 0<WilsonLatticeWindows.plateauWindow n P B (p.1-c))
    (i : Fin 4) (b : PathIndex) (j : Fin 2) (q : Plaquette 4 (doubleIndex n))
    (hq : q∈linkNeighborhood (pathStraightLink (linkAt p i) b j)) :
    dist ((q.1,0) : Link 4 (doubleIndex n)) (doubleSite c,0)≤2*P+2*B+64 := by
  have hpc:=WilsonLatticeWindows.plateauWindow_support_dist hP hB p.1 c hp
  have hd:=dist_blockEdge_zero ((p.1,0) : Link 4 n) (c,0)
  simp only [blockEdge_zero] at hd
  have hscaled : dist ((doubleSite p.1,0) : Link 4 (doubleIndex n)) (doubleSite c,0)≤2*(P+B) := by
    rw [hd]
    exact mul_le_mul_of_nonneg_left hpc (by norm_num)
  have hn:=linkNeighborhood_radius (pathStraightLink (linkAt p i) b j) q hq
  rw [dist_comm] at hn
  have he:=pathStraightLink_near_plaquette p i b j
  have ht1:=dist_triangle (linkAt q 0) (pathStraightLink (linkAt p i) b j)
    ((doubleSite p.1,0) : Link 4 (doubleIndex n))
  have ht2:=dist_triangle (linkAt q 0) ((doubleSite p.1,0) : Link 4 (doubleIndex n)) (doubleSite c,0)
  have hq0 : dist ((q.1,0) : Link 4 (doubleIndex n)) (doubleSite c,0)=
      dist (linkAt q 0) ((doubleSite c,0) : Link 4 (doubleIndex n)) := rfl
  rw [hq0]
  linarith only [hscaled,hn,he,ht1,ht2]

lemma meanDefect_on_plateau_support_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {P B : ℝ} (hP : 0≤P) (hB : 0<B) (c : Site 4 n) (l : Link 4 n)
    (hl : l∈weightedLinkSupport (fun x=>(WilsonLatticeWindows.plateauWindow n P B (x-c))^2)) :
    meanDefect U l≤256*ballWilsonAction U (doubleSite c) (2*P+2*B+64) := by
  let A:=ballWilsonAction U (doubleSite c) (2*P+2*B+64)
  obtain ⟨_,p,hp,hlp⟩:=mem_filter.mp hl
  obtain ⟨i,_,hi⟩:=mem_image.mp hlp
  have hphi : 0<WilsonLatticeWindows.plateauWindow n P B (p.1-c) := by
    have hn:=WilsonLatticeWindows.plateauWindow_nonneg n P B (p.1-c)
    have hp2 : 0<(WilsonLatticeWindows.plateauWindow n P B (p.1-c))^2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm hp)
    nlinarith only [hn,hp2]
  have hr (b : PathIndex) (j : Fin 2) : relativeLink U (pathStraightLink l b j)≤64*A := by
    have h1:=relativeLink_neighborhood_le U (pathStraightLink l b j)
    have h2:=neighborhood_action_le_ball U (pathStraightLink l b j) (doubleSite c) (2*P+2*B+64)
      (fun q hq=>by
        rw [←hi] at hq
        exact path_neighborhood_in_plateau_ball hP hB c p hphi i b j q hq)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  have hpath (b : PathIndex) : potential (path U l b*(blockField U l)⁻¹)≤256*A := by
    have h0:=hr b 0
    have h1:=hr b 1
    norm_num [pathStraightLink] at h0 h1
    have h:=path_potential_le U l b
    linarith only [h0,h1,h]
  rw [meanDefect_eq]
  have h:=mul_le_mul_of_nonneg_left (sum_le_sum (fun b (_ : b∈(univ : Finset PathIndex))=>hpath b))
    (by norm_num : (0:ℝ)≤1/16)
  norm_num only [sum_const,card_univ,PathIndex,MaxwellAveragedBlock.Cell,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,nsmul_eq_mul] at h
  change _≤256*A
  nlinarith only [h]

lemma mean_norm_on_plateau_support {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    {P B : ℝ} (hP : 0≤P) (hB : 0<B) (c : Site 4 n) {δ : ℝ} (hδsmall : δ≤1/(2:ℝ)^200)
    (hlocal : ballWilsonAction U (doubleSite c) (2*P+2*B+64)≤δ)
    (l : Link 4 n)
    (hl : l∈weightedLinkSupport (fun x=>(WilsonLatticeWindows.plateauWindow n P B (x-c))^2)) :
    (1/2:ℝ)≤‖mean U l‖ := by
  have h1:=meanDefect_on_plateau_support_le U hP hB c l hl
  have h2:=SU2WilsonAveragedNormalizer.norm_defect_le_meanDefect U l
  have h3:=mul_le_mul_of_nonneg_left hlocal (by norm_num : (0:ℝ)≤256)
  have h4 : (256:ℝ)*δ≤1/2 := by nlinarith only [hδsmall]
  linarith only [h1,h2,h3,h4]

/-- Literal actual kernel mismatch cost on the links touched by the cutoff. -/
def localSoftPenalty {n : ℕ} (a : Site 4 n → ℝ) (V : Link 4 n → SU2)
    (U : Link 4 (doubleIndex n) → SU2) : ℝ :=
  ∑l : Link 4 n,if l∈weightedLinkSupport a then softGap V U l else 0

lemma weightedChordEnergy_le_softPenalty {n : ℕ} (U : Link 4 (doubleIndex n) → SU2)
    (V : Link 4 n → SU2) {P B : ℝ} (hP : 0≤P) (hB : 0<B) (c : Site 4 n)
    {δ : ℝ} (hδsmall : δ≤1/(2:ℝ)^200)
    (hlocal : ballWilsonAction U (doubleSite c) (2*P+2*B+64)≤δ) :
    weightedChordEnergy (fun x=>(WilsonLatticeWindows.plateauWindow n P B (x-c))^2)
      (SU2WilsonAveragedJets.block U) V≤
      4*localSoftPenalty (fun x=>(WilsonLatticeWindows.plateauWindow n P B (x-c))^2) V U := by
  let a : Site 4 n → ℝ:=fun x=>(WilsonLatticeWindows.plateauWindow n P B (x-c))^2
  unfold weightedChordEnergy localSoftPenalty
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  by_cases hl : l∈weightedLinkSupport a
  · rw [ite_eq_left hl,ite_eq_left hl]
    rw [norm_sub_rev]
    have hM:=mean_norm_on_plateau_support U hP hB c hδsmall hlocal l hl
    have he:=SU2WilsonAveragedJets.soft_link_identity (V l) (mean U l)
    change softGap V U l=(‖mean U l‖/2)*
      ‖quaternion (V l)-quaternion (SU2WilsonAveragedJets.block U l)‖^2 at he
    have hcoef : (1/4:ℝ)≤‖mean U l‖/2 := by linarith only [hM]
    have hp:=mul_le_mul_of_nonneg_right hcoef
      (sq_nonneg ‖quaternion (V l)-quaternion (SU2WilsonAveragedJets.block U l)‖)
    nlinarith only [he,hp]
  · rw [ite_eq_right hl,ite_eq_right hl,mul_zero]

/-- A local comparison for the actual normalized-kernel route, with every soft mismatch retained. -/
theorem local_forceCorrected_soft_comparison {K : ℝ} (hK : 24576≤K)
    {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (V : Link 4 n → SU2)
    {P B : ℝ} (hP : 0≤P) (hB : 0<B) (hBL : B≤(doubleIndex n+3:ℝ)) (c : Site 4 n)
    {δ : ℝ} (hδ : 0≤δ) (hδsmall : δ≤1/(2:ℝ)^200)
    (hlocal : ballWilsonAction U (doubleSite c) (2*P+2*B+64)≤δ) :
    forceCorrectedAction V (fun x=>(WilsonLatticeWindows.plateauWindow n P B (x-c))^2) (1/K)+
        (1/4:ℝ)*weightedCoherentReserve U (plateauPlaquetteWeight n P B c)≤
      forceCorrectedAction U (rescaledPlateauWeight n P B c) (1/K)+
        (((2:ℝ)^72*Real.sqrt δ+(2:ℝ)^22/K)/B^2)*
          ballWilsonAction U (doubleSite c) (2*P+2*B+64)+
        (K+48)*localSoftPenalty (fun x=>(WilsonLatticeWindows.plateauWindow n P B (x-c))^2) V U := by
  have h1:=local_forceCorrected_chord_comparison hK U V hP hB hBL c hδ hδsmall hlocal
  have h2:=weightedChordEnergy_le_softPenalty U V hP hB c hδsmall hlocal
  have hcoef : 0≤K/4+12 := by linarith only [hK]
  have h3:=mul_le_mul_of_nonneg_left h2 hcoef
  have he (r : ℝ) : (K/4+12)*(4*r)=(K+48)*r := by ring
  rw [he] at h3
  exact h1.trans (add_le_add le_rfl h3)


theorem localEnvelope_chord_comparison {K : ℝ} (hK : 24576≤K)
    {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (V : Link 4 n → SU2)
    {P B : ℝ} (hP : 0≤P) (hB : 0<B) (hBL : B≤(doubleIndex n+3:ℝ)) (c : Site 4 n)
    {δ : ℝ} (hδ : 0≤δ) (hδsmall : δ≤1/(2:ℝ)^200)
    (hlocal : ballWilsonAction U (doubleSite c) (2*P+2*B+64)≤δ) :
    localEnvelope K (fun x=>(WilsonLatticeWindows.plateauWindow n P B (x-c))^2) V+
        (1/4:ℝ)*weightedCoherentReserve U (plateauPlaquetteWeight n P B c)≤
      forceCorrectedAction U (rescaledPlateauWeight n P B c) (1/K)+
        (((2:ℝ)^72*Real.sqrt δ+(2:ℝ)^22/K)/B^2)*
          ballWilsonAction U (doubleSite c) (2*P+2*B+64)+
        (K/4+12)*weightedChordEnergy (fun x=>(WilsonLatticeWindows.plateauWindow n P B (x-c))^2)
          (SU2WilsonAveragedJets.block U) V := by
  have hKpos : 0<K:=by linarith only [hK]
  have ht:=localEnvelope_le_competitor hKpos.le
    (fun x=>(WilsonLatticeWindows.plateauWindow n P B (x-c))^2)
    (fun _=>sq_nonneg _) V (SU2WilsonAveragedJets.block U)
  have hd:=plateau_hard_forceCorrected_descent hK U hP hB hBL c hδ hδsmall hlocal
  change localEnvelope K _ V≤weightedWilsonAction (SU2WilsonAveragedJets.block U)
    (plateauPlaquetteWeight n P B c)+_ at ht
  linarith only [ht,hd]

/-- The monotone envelope pays the actual local stochastic mismatch. -/
theorem localEnvelope_soft_comparison {K : ℝ} (hK : 24576≤K)
    {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (V : Link 4 n → SU2)
    {P B : ℝ} (hP : 0≤P) (hB : 0<B) (hBL : B≤(doubleIndex n+3:ℝ)) (c : Site 4 n)
    {δ : ℝ} (hδ : 0≤δ) (hδsmall : δ≤1/(2:ℝ)^200)
    (hlocal : ballWilsonAction U (doubleSite c) (2*P+2*B+64)≤δ) :
    localEnvelope K (fun x=>(WilsonLatticeWindows.plateauWindow n P B (x-c))^2) V+
        (1/4:ℝ)*weightedCoherentReserve U (plateauPlaquetteWeight n P B c)≤
      localEnvelope K (rescaledPlateauWeight n P B c) U+
        (((2:ℝ)^72*Real.sqrt δ+(2:ℝ)^22/K)/B^2)*
          ballWilsonAction U (doubleSite c) (2*P+2*B+64)+
        (K+48)*localSoftPenalty (fun x=>(WilsonLatticeWindows.plateauWindow n P B (x-c))^2) V U := by
  have hKpos : 0<K:=by linarith only [hK]
  have h1:=localEnvelope_chord_comparison hK U V hP hB hBL c hδ hδsmall hlocal
  have h2:=weightedChordEnergy_le_softPenalty U V hP hB c hδsmall hlocal
  have h3:=mul_le_mul_of_nonneg_left h2 (by linarith only [hK] : 0≤K/4+12)
  have he (r : ℝ) : (K/4+12)*(4*r)=(K+48)*r := by ring
  rw [he] at h3
  have hf:=forceCorrectedAction_le_localEnvelope hKpos (rescaledPlateauWeight n P B c)
    (fun _=>sq_nonneg _) (fun x=>by
      have h0:=WilsonLatticeWindows.plateauWindow_nonneg (doubleIndex n) (2*P+B/2+8) ((3/2)*B) (x-doubleSite c)
      have h1:=WilsonLatticeWindows.plateauWindow_le_one (doubleIndex n) (2*P+B/2+8) ((3/2)*B) (x-doubleSite c)
      change (WilsonLatticeWindows.plateauWindow _ _ _ (x-doubleSite c))^2≤1
      nlinarith only [h0,h1]) U
  exact h1.trans (add_le_add (add_le_add hf le_rfl) h3)

open WilsonLatticeWindows

lemma ball_action_le_twice_envelope {K : ℝ} (hK : 96≤K) {n : ℕ}
    (U : Link 4 n → SU2) {P B : ℝ} (hB : 0<B) (c : Site 4 n) :
    ballWilsonAction U c P≤2*localEnvelope K (fun x=>(plateauWindow n P B (x-c))^2) U := by
  have h1:=ball_action_le_plateau U (P:=P) hB c
  have h2:=(localEnvelope_bounds hK (fun x=>(plateauWindow n P B (x-c))^2)
    (fun _=>sq_nonneg _) (fun x=>by
      have h0:=plateauWindow_nonneg n P B (x-c)
      have h1:=plateauWindow_le_one n P B (x-c)
      nlinarith only [h0,h1]) U).1
  change (1/2:ℝ)*weightedWilsonAction U (plateauPlaquetteWeight n P B c)≤_ at h2
  linarith only [h1,h2]

lemma rescaled_plateau_le_control_plateau {n : ℕ} {P B : ℝ} (hB : 0<B) (c : Site 4 n)
    (x : Site 4 (doubleIndex n)) :
    rescaledPlateauWeight n P B c x≤
      (plateauWindow (doubleIndex n) (2*P+2*B+64) ((3/2)*B) (x-doubleSite c))^2 := by
  have h:=plateauWindow_mono_core (n:=doubleIndex n)
    (by linarith only [hB] : 2*P+B/2+8≤2*P+2*B+64)
    (mul_pos (by norm_num : (0:ℝ)<3/2) hB) (x-doubleSite c)
  exact (sq_le_sq₀ (plateauWindow_nonneg _ _ _ _) (plateauWindow_nonneg _ _ _ _)).mpr h

/-- A nested local step with no fixed loss in the leading action coefficient. -/
theorem localEnvelope_nested_step {K : ℝ} (hK : 24576≤K)
    {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) (V : Link 4 n → SU2)
    {P B : ℝ} (hP : 0≤P) (hB : 0<B) (hBL : B≤(doubleIndex n+3:ℝ)) (c : Site 4 n)
    {δ : ℝ} (hδ : 0≤δ) (hδsmall : δ≤1/(2:ℝ)^200)
    (hlocal : 2*localEnvelope K
      (fun x=>(plateauWindow (doubleIndex n) (2*P+2*B+64) ((3/2)*B) (x-doubleSite c))^2) U≤δ) :
    localEnvelope K (fun x=>(plateauWindow n P B (x-c))^2) V+
        (1/4:ℝ)*weightedCoherentReserve U (plateauPlaquetteWeight n P B c)≤
      (1+2*((2:ℝ)^72*Real.sqrt δ+(2:ℝ)^22/K)/B^2)*localEnvelope K
        (fun x=>(plateauWindow (doubleIndex n) (2*P+2*B+64) ((3/2)*B) (x-doubleSite c))^2) U+
        (K+48)*localSoftPenalty (fun x=>(plateauWindow n P B (x-c))^2) V U := by
  have hK0 : 0≤K:=by linarith only [hK]
  have hK96 : 96≤K:=by linarith only [hK]
  have hA:=ball_action_le_twice_envelope hK96 U (P:=2*P+2*B+64)
    (mul_pos (by norm_num : (0:ℝ)<3/2) hB) (doubleSite c)
  have hs:=localEnvelope_soft_comparison hK U V hP hB hBL c hδ hδsmall (hA.trans hlocal)
  have hm:=localEnvelope_mono hK0 (fun _=>sq_nonneg _)
    (rescaled_plateau_le_control_plateau (P:=P) hB c) U
  have he0 : 0≤((2:ℝ)^72*Real.sqrt δ+(2:ℝ)^22/K)/B^2:=by positivity
  have he:=mul_le_mul_of_nonneg_left hA he0
  have hbound:=add_le_add (add_le_add hm he) (le_refl ((K+48)*
    localSoftPenalty (fun x=>(plateauWindow n P B (x-c))^2) V U))
  exact (hs.trans hbound).trans_eq (by ring)

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability
