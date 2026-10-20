import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHistoryStability
import Mettapedia.QuantumTheory.YangMills.WilsonCovariantCutoff
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSpatialWeights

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
explicit outer Wilson action. Neither coefficient is an iteration theorem:
the weighted force must still be paid by the coherent reserve, and the
local hypothesis must still be propagated or its exits priced.

Local control through arbitrary
histories and the identity-reference integrated entropy remain separate.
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
open SU2WilsonBlockIntegration WilsonBlockGauge WilsonCovariantEnergy WilsonActionTaylor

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
