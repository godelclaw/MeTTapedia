import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHistoryStability
import Mettapedia.QuantumTheory.YangMills.WilsonCovariantLocalization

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
a generated density by a bare Wilson law. Local control through arbitrary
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

lemma sum_paths_cubic_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑l : Link 4 n,∑b : PathIndex,potentialCubic (potential (path U l b*(blockField U l)⁻¹)))≤
      16*∑e,potentialCubic (relativeLink U e) := by
  have hp (l : Link 4 n) (b : PathIndex) :
      potentialCubic (potential (path U l b*(blockField U l)⁻¹))≤
        8*(potentialCubic (relativeLink U (MaxwellAveragedBlock.cellPoint l.1 b,l.2))+
          potentialCubic (relativeLink U (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2))) := by
    have ha:=relativeLink_nonneg U (MaxwellAveragedBlock.cellPoint l.1 b,l.2)
    have hb:=relativeLink_nonneg U (MaxwellAveragedBlock.cellPoint l.1 b+step l.2,l.2)
    have h0:=potentialCubic_mono (potential_bounds _).1 (path_potential_le U l b)
    have h1:=potentialCubic_two_le (add_nonneg ha hb)
    have h2:=potentialCubic_add_le ha hb
    nlinarith only [h0,h1,h2]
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

lemma sum_meanDefect_cubic_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑l : Link 4 n,potentialCubic (meanDefect U l))≤536870912*cubicPotentialEnergy U := by
  have hp (l : Link 4 n) : potentialCubic (meanDefect U l)≤
      16*∑b : PathIndex,potentialCubic (potential (path U l b*(blockField U l)⁻¹)) := by
    rw [meanDefect_eq]
    have h:=potentialCubic_weighted_sum_le (univ : Finset PathIndex)
      (fun b=>potential (path U l b*(blockField U l)⁻¹)) (fun _ _=>(potential_bounds _).1)
      (by norm_num : (0:ℝ)≤1/16) (by norm_num : (1/16:ℝ)≤1)
    norm_num only [card_univ,PathIndex,MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin,
      Nat.cast_ofNat,Nat.cast_pow] at h
    exact h
  have h:=sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>hp l)
  rw [←mul_sum] at h
  have hP:=sum_paths_cubic_le U
  have hR:=sum_relativeLink_cubic_le U
  nlinarith only [h,hP,hR]

lemma sum_defectBudget_cubic_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑p : Plaquette 4 n,potentialCubic (defectBudget U p))≤17179869184*cubicPotentialEnergy U := by
  have hp (p : Plaquette 4 n) : potentialCubic (defectBudget U p)≤
      4*∑i : Fin 4,potentialCubic (meanDefect U (linkAt p i)) := by
    have h:=potentialCubic_sum_le (univ : Finset (Fin 4)) (fun i=>meanDefect U (linkAt p i))
      (fun _ _=>meanDefect_nonneg U _)
    norm_num only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at h
    exact h
  have h:=sum_le_sum (fun p (_ : p∈(univ : Finset (Plaquette 4 n)))=>hp p)
  rw [←mul_sum,sum_linkAt_total (fun l : Link 4 n=>potentialCubic (meanDefect U l))] at h
  have hm:=sum_meanDefect_cubic_le U
  have hn:=cubicPotentialEnergy_nonneg U
  nlinarith only [h,hm,hn]

lemma sum_sourceBudget_cubic_le {n : ℕ} (U : Link 4 (doubleIndex n) → SU2) :
    (∑p : Plaquette 4 n,potentialCubic (sourceBudget U p))≤256*cubicPotentialEnergy U := by
  have hp (p : Plaquette 4 n) : potentialCubic (sourceBudget U p)≤
      64*∑b : PathIndex,∑i : Fin 4,
        potentialCubic (potential (holonomy (fun j=>U (linkAt (rectangleSource (MaxwellAveragedBlock.cellPoint p.1 b) p.2 i) j)))) := by
    have h:=potentialCubic_weighted_sum_le (univ : Finset (PathIndex×Fin 4))
      (fun bi=>potential (holonomy (fun j=>U (linkAt (rectangleSource (MaxwellAveragedBlock.cellPoint p.1 bi.1) p.2 bi.2) j))))
      (fun _ _=>(potential_bounds _).1) (by norm_num : (0:ℝ)≤1/16) (by norm_num : (1/16:ℝ)≤1)
    norm_num only [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,PathIndex,
      MaxwellAveragedBlock.Cell,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_mul] at h
    simpa only [sourceBudget,Fintype.sum_prod_type] using h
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
