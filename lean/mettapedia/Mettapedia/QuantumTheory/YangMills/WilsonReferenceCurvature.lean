/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonReferenceSchur

/-!
# Curvature control for the full averaged positive reference

At the ordered reference lift, the actual sixteen-translate block derivative
has a covariant curl reconstruction R. It satisfies R C = I on the odd-odd
coarse-curvature embedding, has counting L2 norm at most one, and obeys
`norm (curl Q f - R curl f) <= 3*theta*norm f` on a regular background.
The three noncommuting transport corrections are retained exactly.

Together with the actual minimizing field of `WilsonReferenceSchur`, this
proves a curvature-relative bound for the complete positive integer reference:

  `referenceSchur >= fieldEnergy / 4460594`.

The curvature window is the minimum of `conditionalGramWindow` and
`1 / (2*(1+82320*inverseBudget*curvatureOperatorBudget))`. This positive
constant precedes spatial volume, Gaussian prior depth and background.
No curvature tensor is replaced by its diagonal flat representation.
On the three physical SU(2) tangent coordinates, the Wilson-normalized
quadratic cost is at least `fieldEnergy / 8921188`.

This fixed reference comparison is not multiplied once per scale. It does
not prove additive running of the coupling, identify the nonlinear current
Hessian with this reference, or bound normalized local source partitions
and connected large-field interfaces under the generated Haar law.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Finset
open scoped Classical Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonAveragedCurl
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonBlockPilot WilsonDyadicGeometry
open WilsonMaxwellBlock MaxwellAveragedBlock SU2WilsonAveragedPaths SU2WilsonAveragedFourier
open WilsonCovariantEnergy WilsonCovariantCommutator WilsonReferenceIntegerPaths
open WilsonReferenceGram WilsonReferenceTangentLift WilsonReferenceSoftBlock
open WilsonBlockGauge WilsonCurlPrincipal

/-- Untransported cell average; it equals the existing site average at the reference lift. -/
def cellAverage {n : ℕ} (f : WilsonCovariantEnergy.Field (doubleIndex n)) : WilsonCovariantEnergy.Field n :=
  (1/16:ℝ) • ∑ε : Cell.Corner,(fun x=>f (cellPoint x ε))

lemma cellAverage_add {n : ℕ} (f g : WilsonCovariantEnergy.Field (doubleIndex n)) :
    cellAverage (f+g)=cellAverage f+cellAverage g := by
  funext x
  simp only [cellAverage,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,sum_add_distrib,smul_add]

lemma cellAverage_sub {n : ℕ} (f g : WilsonCovariantEnergy.Field (doubleIndex n)) :
    cellAverage (f-g)=cellAverage f-cellAverage g := by
  funext x
  simp only [cellAverage,Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,sum_sub_distrib,smul_sub]

lemma sample_norm_sq {n : ℕ} (f : WilsonCovariantEnergy.Field (doubleIndex n)) :
    (∑ε : Cell.Corner,countingNorm (fun x=>f (cellPoint x ε))^2)=countingNorm f^2 := by
  simp only [countingNorm_sq,WilsonCovariantEnergy.energy]
  rw [sum_comm,←Equiv.sum_comp (siteEquiv n),Fintype.sum_prod_type]
  simp only [siteEquiv,Equiv.coe_fn_mk,cellPoint_eq_embed]

lemma cellAverage_counting {n : ℕ} (f : WilsonCovariantEnergy.Field (doubleIndex n)) :
    countingNorm (cellAverage f)≤(1/4:ℝ)*countingNorm f := by
  have ht : countingNorm (∑ε : Cell.Corner,(fun x=>f (cellPoint x ε)))≤
      ∑ε : Cell.Corner,countingNorm (fun x=>f (cellPoint x ε)) := by
    exact countingNorm_sum_le univ _
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : Cell.Corner=>(1:ℝ))
    (fun ε : Cell.Corner=>countingNorm (fun x=>f (cellPoint x ε)))
  simp only [one_mul,one_pow,sum_const,card_univ,show Fintype.card Cell.Corner=16 by decide,
    nsmul_eq_mul,Nat.cast_ofNat,mul_one,sample_norm_sq] at hc
  have hs : (∑ε : Cell.Corner,countingNorm (fun x=>f (cellPoint x ε)))≤4*countingNorm f := by
    have hn : 0≤∑ε : Cell.Corner,countingNorm (fun x=>f (cellPoint x ε)) :=
      sum_nonneg (fun _ _=>countingNorm_nonneg _)
    nlinarith only [hc,hn,countingNorm_nonneg f]
  rw [cellAverage,countingNorm_smul]
  norm_num only [abs_of_pos (show (0:ℝ)<1/16 by norm_num)]
  exact (mul_le_mul_of_nonneg_left (ht.trans hs) (by norm_num : (0:ℝ)≤1/16)).trans_eq (by ring)

lemma fine_forward_pair {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4)
    (f : WilsonCovariantEnergy.Field (doubleIndex n)) (x : Site 4 n) (ε : Cell.Corner) :
    forward (referenceLift U) μ (forward (referenceLift U) μ f) (cellPoint x ε)=
      forward U μ (fun y=>f (cellPoint y ε)) x := by
  have hg := congrArg quaternion (referenceLift_pair U (cellPoint x ε) μ)
  rw [quaternion_mul,lowerSite_cellPoint] at hg
  have hx : cellPoint (x+step μ) ε=cellPoint x ε+step μ+step μ := by
    simpa only [Int.cast_one,one_smul,mul_one,two_smul,add_assoc] using cellPoint_two_zsmul x ε μ 1
  simp only [forward]
  rw [hx]
  rw [←hg,star_mul]
  noncomm_ring

lemma cellAverage_forward_pair {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4)
    (f : WilsonCovariantEnergy.Field (doubleIndex n)) :
    cellAverage (forward (referenceLift U) μ (forward (referenceLift U) μ f))=
      forward U μ (cellAverage f) := by
  funext x
  simp only [cellAverage,Pi.smul_apply,Finset.sum_apply,fine_forward_pair]
  simp only [forward,Pi.smul_apply,Finset.sum_apply,smul_mul_assoc,mul_smul_comm,mul_sum,sum_mul]

open WilsonKineticWindingOperators WilsonFlatKineticComparison

def twoForward {n : ℕ} (U : Link 4 n→SU2) (μ : Fin 4)
    (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  f+forward U μ f

lemma twoForward_counting {n : ℕ} (U : Link 4 n→SU2) (μ : Fin 4)
    (f : WilsonCovariantEnergy.Field n) : countingNorm (twoForward U μ f)≤2*countingNorm f := by
  exact (countingNorm_add_le _ _).trans_eq (by rw [countingNorm_forward];ring)

def planeReconstruct {n : ℕ} (U : Link 4 n→SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field (doubleIndex n)) : WilsonCovariantEnergy.Field n :=
  cellAverage (twoForward (referenceLift U) μ (twoForward (referenceLift U) ν f))

lemma planeReconstruct_counting {n : ℕ} (U : Link 4 n→SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field (doubleIndex n)) :
    countingNorm (planeReconstruct U μ ν f)≤countingNorm f := by
  have h1:=cellAverage_counting (twoForward (referenceLift U) μ (twoForward (referenceLift U) ν f))
  have h2:=twoForward_counting (referenceLift U) μ (twoForward (referenceLift U) ν f)
  have h3:=twoForward_counting (referenceLift U) ν f
  dsimp only [planeReconstruct]
  linarith

def averageBlock {n : ℕ} (U : Link 4 n→SU2)
    (f : ChannelField (Fin 4) (doubleIndex n)) : ChannelField (Fin 4) n :=
  fun μ=>cellAverage (twoForward (referenceLift U) μ (f μ))

lemma cellAverage_eq_siteAverage {n : ℕ} (U : Link 4 n→SU2)
    (f : WilsonCovariantEnergy.Field (doubleIndex n)) :
    cellAverage f=WilsonFlatKineticComparison.siteAverage (referenceLift U) f := by
  funext x
  simp only [cellAverage,WilsonFlatKineticComparison.siteAverage,Pi.smul_apply,Finset.sum_apply,connector_reference,adjointAction_one]

lemma averageBlock_eq_canonical {n : ℕ} (U : Link 4 n→SU2)
    (f : ChannelField (Fin 4) (doubleIndex n)) (μ : Fin 4) (x : Site 4 n) :
    averageBlock U f μ x=canonicalBlock (referenceLift U) (fun e=>f e.2 e.1) (x,μ) := by
  simp only [averageBlock,cellAverage,twoForward,Pi.smul_apply,Finset.sum_apply,
    Pi.add_apply,forward,canonicalBlock,connector_reference,adjointAction,quaternion_one,star_one,one_mul,mul_one]

/-- The ordered transport commutators in the exact block/curl defect. -/
lemma averageBlock_curl_defect {n : ℕ} (U : Link 4 n→SU2)
    (f : ChannelField (Fin 4) (doubleIndex n)) (p : Plane 4) :
    WilsonCurlPrincipal.curl U (averageBlock U f) p-
      planeReconstruct U p.1.1 p.1.2 (WilsonCurlPrincipal.curl (referenceLift U) f p)=
    cellAverage (twoForward (referenceLift U) p.1.1
      (forward (referenceLift U) p.1.1 (forward (referenceLift U) p.1.2 (f p.1.2))-
        forward (referenceLift U) p.1.2 (forward (referenceLift U) p.1.1 (f p.1.2)))+
      (forward (referenceLift U) p.1.1 (forward (referenceLift U) p.1.2 (forward (referenceLift U) p.1.2 (f p.1.1)))-
        forward (referenceLift U) p.1.2 (forward (referenceLift U) p.1.1 (forward (referenceLift U) p.1.2 (f p.1.1))))+
      forward (referenceLift U) p.1.2
        (forward (referenceLift U) p.1.1 (forward (referenceLift U) p.1.2 (f p.1.1))-
          forward (referenceLift U) p.1.2 (forward (referenceLift U) p.1.1 (f p.1.1)))) := by
  simp only [WilsonCurlPrincipal.curl,averageBlock,planeReconstruct,
    ←cellAverage_forward_pair,twoForward,forward_add,forward_sub,cellAverage_add,cellAverage_sub]
  abel

lemma averageBlock_curl_defect_counting {n : ℕ} (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ)
    (f : ChannelField (Fin 4) (doubleIndex n)) (p : Plane 4) :
    countingNorm (WilsonCurlPrincipal.curl U (averageBlock U f) p-
      planeReconstruct U p.1.1 p.1.2 (WilsonCurlPrincipal.curl (referenceLift U) f p))≤
      θ*(countingNorm (f p.1.1)+countingNorm (f p.1.2)) := by
  let V:=referenceLift U
  let μ:=p.1.1
  let ν:=p.1.2
  let comm (g : WilsonCovariantEnergy.Field (doubleIndex n)):=forward V μ (forward V ν g)-forward V ν (forward V μ g)
  have hc (g : WilsonCovariantEnergy.Field (doubleIndex n)) : countingNorm (comm g)≤2*θ*countingNorm g :=
    forward_commutator_regular V θ hθ (referenceLift_regular U θ hθ hreg) μ ν g
  rw [averageBlock_curl_defect]
  change countingNorm (cellAverage (twoForward V μ (comm (f ν))+comm (forward V ν (f μ))+forward V ν (comm (f μ))))≤_
  have h1:=cellAverage_counting (twoForward V μ (comm (f ν))+comm (forward V ν (f μ))+forward V ν (comm (f μ)))
  have h2:=countingNorm_add_le (twoForward V μ (comm (f ν))+comm (forward V ν (f μ))) (forward V ν (comm (f μ)))
  have h3:=countingNorm_add_le (twoForward V μ (comm (f ν))) (comm (forward V ν (f μ)))
  have h4:=twoForward_counting V μ (comm (f ν))
  have h5:=hc (f ν)
  have h6:=hc (forward V ν (f μ))
  have h7:=hc (f μ)
  rw [countingNorm_forward] at h2 h6
  change _≤θ*(countingNorm (f μ)+countingNorm (f ν))
  linarith

def planeEmbed {n : ℕ} (μ ν : Fin 4) (g : WilsonCovariantEnergy.Field n) :
    WilsonCovariantEnergy.Field (doubleIndex n) := fun y=>
  if parity y μ=1 ∧ parity y ν=1 then g (lowerSite y) else 0

lemma twoForward_planeEmbed {n : ℕ} (U : Link 4 n→SU2) (μ ν : Fin 4) (h : μ≠ν)
    (g : WilsonCovariantEnergy.Field n) (x : Site 4 n) (ε : Cell.Corner) :
    twoForward (referenceLift U) μ (twoForward (referenceLift U) ν (planeEmbed μ ν g)) (cellPoint x ε)=g x := by
  simp only [twoForward,Pi.add_apply,forward,planeEmbed,referenceLift,
    parity_add_step_of_ne _ _ _ h.symm,parity_add_step_of_ne _ _ _ h,
    parity_add_step,lowerSite_add_step,parity_cellPoint,lowerSite_cellPoint,
    SU2WilsonAveragedFourier.flip,Function.update_self]
  generalize hμ : ε μ=a
  generalize hν : ε ν=b
  fin_cases a <;> fin_cases b <;> simp [quaternion_one]

lemma planeReconstruct_embed {n : ℕ} (U : Link 4 n→SU2) (μ ν : Fin 4) (h : μ≠ν)
    (g : WilsonCovariantEnergy.Field n) : planeReconstruct U μ ν (planeEmbed μ ν g)=g := by
  funext x
  simp only [planeReconstruct,cellAverage,Pi.smul_apply,twoForward_planeEmbed U μ ν h,
    sum_const,card_univ,show Fintype.card Cell.Corner=16 by decide]
  rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num

/-- Joint counting L2 norm over sites and channels, without volume normalization. -/
def totalNorm {ι : Type*} [Fintype ι] {n : ℕ} (f : ChannelField ι n) : ℝ :=
  ‖(WithLp.toLp 2 (fun q : Site 4 n×ι=>f q.2 q.1) : PiLp 2 (fun _ : Site 4 n×ι=>ℍ[ℝ]))‖

lemma totalNorm_nonneg {ι : Type*} [Fintype ι] {n : ℕ} (f : ChannelField ι n) : 0≤totalNorm f := norm_nonneg _

lemma totalNorm_sq {ι : Type*} [Fintype ι] {n : ℕ} (f : ChannelField ι n) :
    totalNorm f^2=∑i,countingNorm (f i)^2 := by
  rw [totalNorm,PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,sum_comm]
  simp only [countingNorm_sq,WilsonCovariantEnergy.energy]

lemma totalNorm_add_le {ι : Type*} [Fintype ι] {n : ℕ} (f g : ChannelField ι n) :
    totalNorm (f+g)≤totalNorm f+totalNorm g :=
  norm_add_le (WithLp.toLp 2 (fun q : Site 4 n×ι=>f q.2 q.1) : PiLp 2 (fun _ : Site 4 n×ι=>ℍ[ℝ]))
    (WithLp.toLp 2 (fun q : Site 4 n×ι=>g q.2 q.1))

lemma totalNorm_neg {ι : Type*} [Fintype ι] {n : ℕ} (f : ChannelField ι n) :
    totalNorm (-f)=totalNorm f :=
  norm_neg (WithLp.toLp 2 (fun q : Site 4 n×ι=>f q.2 q.1) : PiLp 2 (fun _ : Site 4 n×ι=>ℍ[ℝ]))

lemma totalNorm_curl_sq {n : ℕ} (U : Link 4 n→SU2) (A : Link 4 n→ℍ[ℝ]) :
    totalNorm (WilsonCurlPrincipal.curl U (fun μ x=>A (x,μ)))^2=fieldEnergy U A := by
  simp only [totalNorm_sq,countingNorm_sq,WilsonCovariantEnergy.energy,fieldEnergy,Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro p _
  rw [curl_eq_fieldCurl]

lemma plane_incidence (a : Fin 4→ℝ) : (∑p : Plane 4,(a p.1.1+a p.1.2))=3*∑μ,a μ := by
  rw [WilsonCurvatureFourier.sum_plane_four,Fin.sum_univ_four]
  ring

def reconstruct {n : ℕ} (U : Link 4 n→SU2)
    (g : ChannelField (Plane 4) (doubleIndex n)) : ChannelField (Plane 4) n :=
  fun p=>planeReconstruct U p.1.1 p.1.2 (g p)

lemma reconstruct_add {n : ℕ} (U : Link 4 n→SU2)
    (g h : ChannelField (Plane 4) (doubleIndex n)) : reconstruct U (g+h)=reconstruct U g+reconstruct U h := by
  funext p
  simp only [reconstruct,Pi.add_apply,planeReconstruct,twoForward,forward_add,cellAverage_add]
  abel

lemma reconstruct_norm {n : ℕ} (U : Link 4 n→SU2)
    (g : ChannelField (Plane 4) (doubleIndex n)) : totalNorm (reconstruct U g)≤totalNorm g := by
  apply (sq_le_sq₀ (totalNorm_nonneg _) (totalNorm_nonneg _)).mp
  simp only [totalNorm_sq]
  exact sum_le_sum (fun p _=>(sq_le_sq₀ (countingNorm_nonneg _) (countingNorm_nonneg _)).mpr
    (planeReconstruct_counting U p.1.1 p.1.2 (g p)))

lemma reconstruct_reference_curl {n : ℕ} (U : Link 4 n→SU2) (A : Link 4 n→ℍ[ℝ]) :
    reconstruct U (WilsonCurlPrincipal.curl (referenceLift U) (fun μ x=>referenceJet A (x,μ)))=
      WilsonCurlPrincipal.curl U (fun μ x=>A (x,μ)) := by
  funext p
  have he : WilsonCurlPrincipal.curl (referenceLift U) (fun μ x=>referenceJet A (x,μ)) p=
      planeEmbed p.1.1 p.1.2 (WilsonCurlPrincipal.curl U (fun μ x=>A (x,μ)) p) := by
    funext x
    rw [curl_eq_fieldCurl,fieldCurl_referenceJet]
    simp only [planeEmbed,curl_eq_fieldCurl]
  exact (congrArg (planeReconstruct U p.1.1 p.1.2) he).trans
    (planeReconstruct_embed U p.1.1 p.1.2 (ne_of_lt p.2) _)

lemma averageBlock_curl_defect_norm {n : ℕ} (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ)
    (f : ChannelField (Fin 4) (doubleIndex n)) :
    totalNorm (WilsonCurlPrincipal.curl U (averageBlock U f)-reconstruct U (WilsonCurlPrincipal.curl (referenceLift U) f))≤
      3*θ*totalNorm f := by
  have hs : (totalNorm (WilsonCurlPrincipal.curl U (averageBlock U f)-reconstruct U (WilsonCurlPrincipal.curl (referenceLift U) f)))^2≤
      6*θ^2*totalNorm f^2 := by
    rw [totalNorm_sq,totalNorm_sq]
    calc
      _≤∑p : Plane 4,(2*θ^2)*(countingNorm (f p.1.1)^2+countingNorm (f p.1.2)^2) := by
        apply sum_le_sum
        intro p _
        have hp:=averageBlock_curl_defect_counting U θ hθ hreg f p
        have hsq:=(sq_le_sq₀ (countingNorm_nonneg _) (mul_nonneg hθ
          (add_nonneg (countingNorm_nonneg _) (countingNorm_nonneg _)))).mpr hp
        change countingNorm (WilsonCurlPrincipal.curl U (averageBlock U f) p-planeReconstruct U p.1.1 p.1.2 (WilsonCurlPrincipal.curl (referenceLift U) f p))^2≤_
        nlinarith [sq_nonneg (θ*(countingNorm (f p.1.1)-countingNorm (f p.1.2)))]
      _= _ := by rw [←mul_sum,plane_incidence (fun μ=>countingNorm (f μ)^2)];ring
  have hf:=totalNorm_nonneg f
  have hn:=totalNorm_nonneg (WilsonCurlPrincipal.curl U (averageBlock U f)-reconstruct U (WilsonCurlPrincipal.curl (referenceLift U) f))
  apply (sq_le_sq₀ hn (mul_nonneg (mul_nonneg (by norm_num) hθ) hf)).mp
  nlinarith [sq_nonneg (θ*totalNorm f)]

lemma curl_norm {n : ℕ} (U : Link 4 n→SU2) (f : ChannelField (Fin 4) n) :
    totalNorm (WilsonCurlPrincipal.curl U f)≤5*totalNorm f := by
  have hp (p : Plane 4) : countingNorm (WilsonCurlPrincipal.curl U f p)≤2*(countingNorm (f p.1.1)+countingNorm (f p.1.2)) := by
    have he : WilsonCurlPrincipal.curl U f p=
        (forward U p.1.1 (f p.1.2)+ -(f p.1.2))+ -(forward U p.1.2 (f p.1.1)+ -(f p.1.1)) := by
      simp only [WilsonCurlPrincipal.curl,sub_eq_add_neg]
    rw [he]
    have h1:=countingNorm_add_le (forward U p.1.1 (f p.1.2)+ -(f p.1.2)) (-(forward U p.1.2 (f p.1.1)+ -(f p.1.1)))
    have h2:=countingNorm_add_le (forward U p.1.1 (f p.1.2)) (-(f p.1.2))
    have h3:=countingNorm_add_le (forward U p.1.2 (f p.1.1)) (-(f p.1.1))
    simp only [countingNorm_neg,countingNorm_forward] at h1 h2 h3
    linarith
  have hs : totalNorm (WilsonCurlPrincipal.curl U f)^2≤24*totalNorm f^2 := by
    rw [totalNorm_sq,totalNorm_sq]
    calc
      _≤∑p : Plane 4,8*(countingNorm (f p.1.1)^2+countingNorm (f p.1.2)^2) := by
        apply sum_le_sum
        intro p _
        have hsq:=(sq_le_sq₀ (countingNorm_nonneg _) (mul_nonneg (by norm_num)
          (add_nonneg (countingNorm_nonneg _) (countingNorm_nonneg _)))).mpr (hp p)
        nlinarith [sq_nonneg (countingNorm (f p.1.1)-countingNorm (f p.1.2))]
      _=_ := by rw [←mul_sum,plane_incidence (fun μ=>countingNorm (f μ)^2)];ring
  nlinarith [totalNorm_nonneg f,totalNorm_nonneg (WilsonCurlPrincipal.curl U f),sq_nonneg (totalNorm f)]

lemma curl_add {n : ℕ} (U : Link 4 n→SU2) (f g : ChannelField (Fin 4) n) :
    WilsonCurlPrincipal.curl U (f+g)=WilsonCurlPrincipal.curl U f+WilsonCurlPrincipal.curl U g := by
  funext p
  simp only [WilsonCurlPrincipal.curl,Pi.add_apply,forward_add]
  abel

lemma coarse_curl_reconstruction {n : ℕ} (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (A : Link 4 n→ℍ[ℝ])
    (f : ChannelField (Fin 4) (doubleIndex n)) :
    totalNorm (WilsonCurlPrincipal.curl U (fun μ x=>A (x,μ)))≤
      totalNorm (WilsonCurlPrincipal.curl (referenceLift U) ((fun μ x=>referenceJet A (x,μ))+f))+
        5*totalNorm (averageBlock U f)+3*θ*totalNorm f := by
  let X:=reconstruct U (WilsonCurlPrincipal.curl (referenceLift U) ((fun μ x=>referenceJet A (x,μ))+f))
  let Y:=WilsonCurlPrincipal.curl U (averageBlock U f)
  let Z:=Y-reconstruct U (WilsonCurlPrincipal.curl (referenceLift U) f)
  have he : WilsonCurlPrincipal.curl U (fun μ x=>A (x,μ))=(X+ -Y)+Z := by
    dsimp only [X,Y,Z]
    rw [curl_add,reconstruct_add,reconstruct_reference_curl]
    abel
  rw [he]
  have ht1:=totalNorm_add_le (X+ -Y) Z
  have ht2:=totalNorm_add_le X (-Y)
  rw [totalNorm_neg] at ht2
  have hr:=reconstruct_norm U (WilsonCurlPrincipal.curl (referenceLift U) ((fun μ x=>referenceJet A (x,μ))+f))
  have hc:=curl_norm U (averageBlock U f)
  have hd:=averageBlock_curl_defect_norm U θ hθ hreg f
  change totalNorm X≤_ at hr
  change totalNorm Y≤_ at hc
  change totalNorm Z≤_ at hd
  linarith

open SU2WilsonAveragedCartanJets SU2WilsonAveragedRooted SU2WilsonAveragedHaarFrames SU2WilsonAveragedAlias
open WilsonConditionalInverse WilsonCurlGram WilsonKineticWinding WilsonKineticReference

lemma totalNorm_extend {n : ℕ} (f : RootHilbert n) :
    totalNorm (fun μ x=>extendFree n f (x,μ))=‖f‖ := by
  apply (sq_eq_sq₀ (totalNorm_nonneg _) (norm_nonneg _)).mp
  rw [totalNorm,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Eq.symm
  apply Fintype.sum_of_injective (freeEdge n) (freeEdge_injective n)
    (fun i=>‖f i‖^2) (fun e=>‖extendFree n f e‖^2)
  · intro e he
    have ht : IsTree e := by
      by_contra ht
      exact he (freeEdge_surjective n e ht)
    rw [extendFree_tree n f e ht,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0)]
  · intro i
    rw [extendFree_freeEdge]

lemma averageBlock_extend {n : ℕ} (U : Link 4 n→SU2) (f : RootHilbert n) :
    averageBlock U (fun μ x=>extendFree n f (x,μ))=softBlock U f := by
  funext μ x
  rw [averageBlock_eq_canonical,canonicalBlock_reference_free]

lemma softEnergy_totalNorm {n : ℕ} (U : Link 4 n→SU2) (f : RootHilbert n) :
    softEnergy U f=totalNorm (softBlock U f)^2 := by
  simp only [softEnergy,totalNorm_sq,pairing_self,countingNorm_sq]

lemma fineGram_curl_lower {n : ℕ} (j : ℕ) (U : Link 4 n→SU2) (f : FineHilbert n) :
    wilsonReserve*totalNorm (WilsonCurlPrincipal.curl U (fun μ x=>f (x,μ)))^2≤
      ⟪f,fineGramLinear j U f⟫_ℝ := by
  change _≤⟪f,fineGramHilbert j U f⟫_ℝ
  rw [fineGramHilbert_pairing,positiveFine_energy,totalNorm_sq,mul_sum]
  apply sum_le_sum
  intro p _
  rw [countingNorm_sq]
  exact le_add_of_nonneg_right (sum_nonneg (fun _ _=>sq_nonneg _))

lemma translatedCost_curl_lower {n : ℕ} (j : ℕ) (U : Link 4 n→SU2)
    (A : Link 4 n→ℍ[ℝ]) (f : RootHilbert n) :
    wilsonReserve*totalNorm (WilsonCurlPrincipal.curl (referenceLift U)
      ((fun μ x=>referenceJet A (x,μ))+(fun μ x=>extendFree n f (x,μ))))^2+
      4*totalNorm (softBlock U f)^2≤translatedCost j U A f := by
  rw [translatedCost,softEnergy_totalNorm]
  exact add_le_add (fineGram_curl_lower j (referenceLift U) (liftCoarse A+insertRoot f)) le_rfl

lemma minimizer_norm {n : ℕ} (j : ℕ) (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hθupper : θ≤conditionalGramWindow)
    (A : Link 4 n→ℍ[ℝ]) :
    ‖-(conditionalGramEquiv j U θ hθ hreg hθupper).symm (curvatureSource j U A)‖≤
      (27440*inverseBudget*curvatureOperatorBudget)*totalNorm (WilsonCurlPrincipal.curl U (fun μ x=>A (x,μ))) := by
  rw [norm_neg]
  have hi:=conditionalGram_inverse_weighted j U θ hθ hreg hθupper 0 le_rfl
    (by positivity [factorDecayRate_pos]) (by positivity [filterRate_pos]) 0 (curvatureSource j U A)
  simp only [rootWeightedNorm_zero,WithLp.toLp_ofLp] at hi
  have hs:=curvatureSource_norm_sq j U A
  rw [←totalNorm_curl_sq] at hs
  have hn:=totalNorm_nonneg (WilsonCurlPrincipal.curl U (fun μ x=>A (x,μ)))
  have hb : ‖curvatureSource j U A‖≤40*curvatureOperatorBudget*totalNorm (WilsonCurlPrincipal.curl U (fun μ x=>A (x,μ))) := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) curvatureOperatorBudget_pos.le) hn)).mp
    nlinarith [sq_nonneg (curvatureOperatorBudget*totalNorm (WilsonCurlPrincipal.curl U (fun μ x=>A (x,μ))))]
  exact hi.trans ((mul_le_mul_of_nonneg_left hb (by positivity [inverseBudget_pos])).trans_eq (by ring))

/-- A fixed window absorbing the reconstruction error at the actual minimizer. -/
def curvatureWindow : ℝ := min conditionalGramWindow (1/(2*(1+82320*inverseBudget*curvatureOperatorBudget)))

lemma curvatureWindow_pos : 0<curvatureWindow := by
  exact lt_min conditionalGramWindow_pos (by positivity [inverseBudget_pos,curvatureOperatorBudget_pos])

lemma curvatureWindow_le : curvatureWindow≤conditionalGramWindow := min_le_left _ _

lemma curvatureWindow_absorb (θ : ℝ) (hθ : θ≤curvatureWindow) :
    3*θ*(27440*inverseBudget*curvatureOperatorBudget)≤1/2 := by
  have hK : 0≤82320*inverseBudget*curvatureOperatorBudget := by positivity [inverseBudget_pos,curvatureOperatorBudget_pos]
  have hh:=hθ.trans (min_le_right conditionalGramWindow (1/(2*(1+82320*inverseBudget*curvatureOperatorBudget))))
  have hm:=mul_le_mul_of_nonneg_right hh hK
  have hx : (1/(2*(1+82320*inverseBudget*curvatureOperatorBudget)))*(82320*inverseBudget*curvatureOperatorBudget)≤1/2 := by
    rw [one_div_mul_eq_div,div_le_iff₀ (by positivity)]
    linarith
  nlinarith [hm.trans hx]

/-- Fixed reference curvature comparison; not an iterative coupling decrement. -/
def kineticRatio : ℝ := wilsonReserve/(8+50*wilsonReserve)

lemma kineticRatio_pos : 0<kineticRatio := by
  unfold kineticRatio
  positivity [wilsonReserve_pos]

lemma referenceSchur_curvature_lower {n : ℕ} (j : ℕ) (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hsmall : θ≤curvatureWindow)
    (A : Link 4 n→ℍ[ℝ]) :
    kineticRatio*fieldEnergy U A≤referenceSchur j U θ hθ hreg (hsmall.trans curvatureWindow_le) A := by
  let hu:=hsmall.trans curvatureWindow_le
  let f : RootHilbert n:= -(conditionalGramEquiv j U θ hθ hreg hu).symm (curvatureSource j U A)
  let c:=totalNorm (WilsonCurlPrincipal.curl U (fun μ x=>A (x,μ)))
  let a:=totalNorm (WilsonCurlPrincipal.curl (referenceLift U)
    ((fun μ x=>referenceJet A (x,μ))+(fun μ x=>extendFree n f (x,μ))))
  let b:=totalNorm (softBlock U f)
  have hc : 0≤c:=totalNorm_nonneg _
  have ha : 0≤a:=totalNorm_nonneg _
  have hb : 0≤b:=totalNorm_nonneg _
  have hr:=coarse_curl_reconstruction U θ hθ hreg A (fun μ x=>extendFree n f (x,μ))
  rw [averageBlock_extend,totalNorm_extend] at hr
  change c≤a+5*b+3*θ*‖f‖ at hr
  have hf:=minimizer_norm j U θ hθ hreg hu A
  change ‖f‖≤(27440*inverseBudget*curvatureOperatorBudget)*c at hf
  have hscaled:=mul_le_mul_of_nonneg_left hf (mul_nonneg (by norm_num : (0:ℝ)≤3) hθ)
  have habs:=mul_le_mul_of_nonneg_right (curvatureWindow_absorb θ hsmall) hc
  have hca : c≤2*a+10*b := by nlinarith [hscaled,habs]
  have hsq : c^2≤8*a^2+200*b^2 := by
    have hs:=(sq_le_sq₀ hc (by positivity)).mpr hca
    nlinarith [sq_nonneg (a-5*b)]
  have he:=translatedCost_curl_lower j U A f
  change wilsonReserve*a^2+4*b^2≤translatedCost j U A f at he
  have hmin : translatedCost j U A f=referenceSchur j U θ hθ hreg hu A := by
    rw [translatedCost_complete_square j U θ hθ hreg hu]
    simp only [f,neg_add_cancel,map_zero,inner_zero_left,add_zero]
  rw [hmin] at he
  have hd : 0<8+50*wilsonReserve := by positivity [wilsonReserve_pos]
  have hew:=mul_le_mul_of_nonneg_left he hd.le
  have hsw:=mul_le_mul_of_nonneg_left hsq wilsonReserve_pos.le
  rw [←totalNorm_curl_sq,kineticRatio,div_mul_eq_mul_div,div_le_iff₀ hd]
  change wilsonReserve*c^2≤referenceSchur j U θ hθ hreg hu A*(8+50*wilsonReserve)
  nlinarith [sq_nonneg (wilsonReserve*a),sq_nonneg b]

lemma kineticRatio_value : kineticRatio=1/4460594 := by
  norm_num [kineticRatio,wilsonReserve]

lemma constrainedCost_curvature_lower {n : ℕ} (j : ℕ) (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hsmall : θ≤curvatureWindow)
    (A : Link 4 n→ℍ[ℝ]) (f : RootHilbert n) :
    kineticRatio*fieldEnergy U A≤constrainedCost j U A f :=
  (referenceSchur_curvature_lower j U θ hθ hreg hsmall A).trans
    ((constrainedCost_minimum j U θ hθ hreg (hsmall.trans curvatureWindow_le) A).1 f)

open WilsonKineticResponse WilsonFlatKineticElimination

lemma physical_curvature_lower {n : ℕ} (j : ℕ) (U : Link 4 n→SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (hsmall : θ≤curvatureWindow)
    (A : Link 4 n→Vector) (a : SU2WilsonAveragedRooted.Tangent n) :
    (1/8921188:ℝ)*fieldEnergy U (fun e=>imaginary (A e))≤
      (1/2:ℝ)*integerQuadratic j (referenceLift U) (fun e=>vectorL (rootJet n a e))+
      2*∑e : Link 4 n,‖rootBlockL n U a e-imaginary (A e)‖^2 := by
  have h:=constrainedCost_curvature_lower j U θ hθ hreg hsmall (fun e=>imaginary (A e)) (imaginaryRoot a)
  rw [constrainedCost_physical,kineticRatio_value] at h
  linarith

end Mettapedia.QuantumTheory.YangMills.WilsonAveragedCurl
