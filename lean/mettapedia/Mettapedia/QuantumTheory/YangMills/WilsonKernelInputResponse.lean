import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedFisher
import Mettapedia.QuantumTheory.YangMills.WilsonOrderedLie
import Mettapedia.QuantumTheory.YangMills.WilsonKernelGlobalJets

/-!
# Input scores of the actual averaged Wilson kernel

The first variation differentiates each ordered link occurrence and both
common-endpoint connectors. The logarithmic Haar normalizer is retained,
including at zero path mean. All statements concern the actual kernel.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
noncomputable section
open MeasureTheory Finset
open scoped Quaternion InnerProductSpace Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonKernelInputResponse
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open WilsonKernelOutputResponse WilsonGeneratedFisher
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock SU2WilsonAveragedPaths
open MaxwellAveragedBlock

local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

def walkDifferential {n : ℕ} (U : Field n) (D : Link 4 n→ℍ)
    (x : Site 4 n) : List (Fin 4)→ℍ
  | []=>0
  | μ::ds=>D (x,μ)*quaternion (walk U (x+step μ) ds)+
      quaternion (U (x,μ))*walkDifferential U D (x+step μ) ds

@[fun_prop] lemma continuous_walkDifferential {n : ℕ} (x : Site 4 n) (ds : List (Fin 4)) :
    Continuous (fun p : Field n×(Link 4 n→ℍ)=>walkDifferential p.1 p.2 x ds) :=by
  induction ds generalizing x with
  | nil=>exact continuous_const
  | cons μ ds ih=>
    unfold walkDifferential
    have hD : Continuous (fun p : Field n×(Link 4 n→ℍ)=>p.2 (x,μ)):=by fun_prop
    have hU : Continuous (fun p : Field n×(Link 4 n→ℍ)=>quaternion (p.1 (x,μ))):=by fun_prop
    exact (hD.mul (continuous_quaternion.comp ((continuous_walk _ _).comp continuous_fst))).add
      (hU.mul (ih _))

lemma hasDerivAt_walk {n : ℕ} (U : ℝ→Field n) (D : Link 4 n→ℍ) (t : ℝ)
    (hU : ∀l,HasDerivAt (fun u=>quaternion (U u l)) (D l) t)
    (x : Site 4 n) (ds : List (Fin 4)) :
    HasDerivAt (fun u=>quaternion (walk (U u) x ds)) (walkDifferential (U t) D x ds) t :=by
  induction ds generalizing x with
  | nil=>simpa only [walk,walkDifferential,quaternion_one] using hasDerivAt_const t (1:ℍ)
  | cons μ ds ih=>
    convert! (hU (x,μ)).mul (ih (x+step μ)) using 1
    funext u;simp only [walk,quaternion_mul];rfl

def pathDifferential {n : ℕ} (U : Field (doubleIndex n)) (D : Link 4 (doubleIndex n)→ℍ)
    (l : Link 4 n) (ε : MaxwellAveragedBlock.Cell 4) : ℍ :=
  ((walkDifferential U D (doubleSite l.1) (directions ε)*quaternion (U (cellPoint l.1 ε,l.2))+
    quaternion (connector U l.1 ε)*D (cellPoint l.1 ε,l.2))*quaternion (U (cellPoint l.1 ε+step l.2,l.2))+
    (quaternion (connector U l.1 ε)*quaternion (U (cellPoint l.1 ε,l.2)))*D (cellPoint l.1 ε+step l.2,l.2))*
      star (quaternion (connector U (l.1+step l.2) ε))+
    ((quaternion (connector U l.1 ε)*quaternion (U (cellPoint l.1 ε,l.2)))*
      quaternion (U (cellPoint l.1 ε+step l.2,l.2)))*
        star (walkDifferential U D (doubleSite (l.1+step l.2)) (directions ε))

@[fun_prop] lemma continuous_pathDifferential {n : ℕ} (l : Link 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    Continuous (fun p : Field (doubleIndex n)×(Link 4 (doubleIndex n)→ℍ)=>pathDifferential p.1 p.2 l ε) :=by
  unfold pathDifferential
  fun_prop

lemma hasDerivAt_path {n : ℕ} (U : ℝ→Field (doubleIndex n)) (D : Link 4 (doubleIndex n)→ℍ) (t : ℝ)
    (hU : ∀l,HasDerivAt (fun u=>quaternion (U u l)) (D l) t)
    (l : Link 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    HasDerivAt (fun u=>quaternion (path (U u) l ε)) (pathDifferential (U t) D l ε) t :=by
  have hc (x : Site 4 n):=hasDerivAt_walk U D t hU (doubleSite x) (directions ε)
  have h:=(((hc l.1).mul (hU (cellPoint l.1 ε,l.2))).mul
    (hU (cellPoint l.1 ε+step l.2,l.2))).mul ((hc (l.1+step l.2)).star)
  convert! h using 1
  funext u;simp only [path,connector,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star];rfl

def meanDifferential {n : ℕ} (U : Field (doubleIndex n)) (D : Link 4 (doubleIndex n)→ℍ)
    (l : Link 4 n) : ℍ :=(1/16:ℝ) • ∑ε : MaxwellAveragedBlock.Cell 4,pathDifferential U D l ε

@[fun_prop] lemma continuous_meanDifferential {n : ℕ} (l : Link 4 n) :
    Continuous (fun p : Field (doubleIndex n)×(Link 4 (doubleIndex n)→ℍ)=>meanDifferential p.1 p.2 l) :=by
  have h := continuous_finsetSum (univ : Finset (MaxwellAveragedBlock.Cell 4))
    (fun ε _ => continuous_pathDifferential l ε)
  have hs := (continuous_const (y := (1/16:ℝ))).smul h
  exact hs

lemma hasDerivAt_mean {n : ℕ} (U : ℝ→Field (doubleIndex n)) (D : Link 4 (doubleIndex n)→ℍ) (t : ℝ)
    (hU : ∀l,HasDerivAt (fun u=>quaternion (U u l)) (D l) t) (l : Link 4 n) :
    HasDerivAt (fun u=>mean (U u) l) (meanDifferential (U t) D l) t :=
  (HasDerivAt.fun_sum (fun ε (_ : ε∈(univ : Finset (MaxwellAveragedBlock.Cell 4)))=>
    hasDerivAt_path U D t hU l ε)).const_smul (1/16:ℝ)

def tangent {ι : Type} (a : ι→Frame) (c : ι→ℝ) (U : ι→SU2) : ι→ℍ :=
  fun l=>c l • (generator (a l)*quaternion (U l))

@[fun_prop] lemma continuous_tangent {ι : Type} (a : ι→Frame) (c : ι→ℝ) :
    Continuous (tangent a c) :=by unfold tangent;fun_prop

lemma hasDerivAt_rotation {ι : Type} (a : ι→Frame) (c : ι→ℝ) (U : ι→SU2) (t : ℝ) (l : ι) :
    HasDerivAt (fun u=>quaternion (rotation a c u U l)) (tangent a c (rotation a c t U) l) t :=by
  have h0 : HasDerivAt (fun r : ℝ=>quaternion (flow (a l) r*(flow (a l) (c l*t)*U l)))
      (generator (a l)*quaternion (flow (a l) (c l*t)*U l)) (c l*(t-t)):=by
    simpa only [sub_self,mul_zero] using WilsonOrderedLie.hasDerivAt_quaternion_flow (a l) (flow (a l) (c l*t)*U l)
  have h:=h0.scomp t (((hasDerivAt_id t).sub_const t).const_mul (c l))
  have he (u : ℝ):flow (a l) (c l*(u-t))*(flow (a l) (c l*t)*U l)=flow (a l) (c l*u)*U l:=by
    rw [←mul_assoc, ←flow_add]
    rw [show c l * (u - t) + c l * t = c l * u by ring]
  simp only [Function.comp_def, id_eq, he, mul_one] at h
  exact h

def centerScore (s : ℝ) (q d : ℍ) (v : SU2) : ℝ :=
  s*pairing v d-fderiv ℝ (fun q : ℍ=>Real.log (Z s q)) q d

/-- The differentiated normalizer subtracts the exact one-link Haar mean. -/
lemma centerScore_eq (s : ℝ) (q d : ℍ) (v : SU2) :
    centerScore s q d v=s*(pairing v d-WilsonBlockElimination.expectation volume
      (weight s q) (WilsonKernelGlobalJets.pairingMark d)) :=by
  rw [centerScore,WilsonKernelGlobalJets.logZ_fderiv]
  ring

@[fun_prop] lemma continuous_centerScore (s : ℝ) (v : SU2) :
    Continuous (fun p : ℍ×ℍ=>centerScore s p.1 p.2 v) :=by
  have hL:=((SU2WilsonAveragedStein.contDiff_Z s).log (fun q=>(Z_pos s q).ne')).continuous_fderiv (by simp)
  unfold centerScore pairing
  have hp : Continuous (fun p : ℍ×ℍ=>s*⟪quaternion v,p.2⟫_ℝ):=by fun_prop
  exact hp.sub ((hL.comp continuous_fst).clm_apply continuous_snd)

lemma hasDerivAt_rho_center (s : ℝ) (q : ℝ→ℍ) (d : ℍ) (t : ℝ) (hq : HasDerivAt q d t) (v : SU2) :
    HasDerivAt (fun u=>rho s (q u) v) (rho s (q t) v*centerScore s (q t) d v) t :=by
  have hp:HasDerivAt (fun u=>s*pairing v (q u)) (s*pairing v d) t:=by
    simpa only [pairing,inner_zero_left,add_zero] using ((hasDerivAt_const t (quaternion v)).inner ℝ hq).const_mul s
  have hz:=(((SU2WilsonAveragedStein.contDiff_Z s).log (fun q=>(Z_pos s q).ne')).differentiable
    (by simp) (q t)).hasFDerivAt.comp_hasDerivAt t hq
  have h:=(hp.sub hz).exp
  have he (u : ℝ):Real.exp (s*pairing v (q u)-Real.log (Z s (q u)))=rho s (q u) v:=by
    rw [Real.exp_sub,Real.exp_log (Z_pos s (q u))];rfl
  simpa only [Pi.sub_apply,Function.comp_def,he,centerScore,mul_comm] using h

/-- The literal kernel row at a fixed next retained field. -/
def rowWeight (n : ℕ) (s : ℝ) (V : Field n) : C(Field (doubleIndex n),ℝ) :=
  (SU2WilsonAveragedBlock.density n s).curry V

lemma rowWeight_pos (n : ℕ) (s : ℝ) (V : Field n) : ∀U,0<rowWeight n s V U :=
  fun U=>SU2WilsonAveragedBlock.density_pos n s (V,U)

/-- All next-kernel input terms, including the derivative of each Haar normalizer. -/
def inputScore (n : ℕ) (s : ℝ) (V : Field n)
    (a : Link 4 (doubleIndex n)→Frame) (c : Link 4 (doubleIndex n)→ℝ) : C(Field (doubleIndex n),ℝ) :=
  ⟨fun U=>∑l,centerScore s (mean U l) (meanDifferential U (tangent a c U) l) (V l),by
    apply continuous_finsetSum
    intro l _
    have hD : Continuous (fun U : Field (doubleIndex n)=>meanDifferential U (tangent a c U) l):=by
      convert! (continuous_meanDifferential l).comp (continuous_id.prodMk (continuous_tangent a c)) using 1
    convert! (continuous_centerScore s (V l)).comp ((continuous_mean l).prodMk hD) using 1⟩

theorem hasDerivAt_rowWeight (n : ℕ) (s : ℝ) (V : Field n)
    (a : Link 4 (doubleIndex n)→Frame) (c : Link 4 (doubleIndex n)→ℝ)
    (U : Field (doubleIndex n)) (t : ℝ) :
    HasDerivAt (fun u=>rowWeight n s V (rotation a c u U))
      (rowWeight n s V (rotation a c t U)*inputScore n s V a c (rotation a c t U)) t :=by
  have h:=HasDerivAt.fun_finsetProd (u:=univ) (fun l _=>
    hasDerivAt_rho_center s (fun u=>mean (rotation a c u U) l) _ t
      (hasDerivAt_mean (fun u=>rotation a c u U) _ t (hasDerivAt_rotation a c U t) l) (V l))
  convert! h using 1
  change (∏l,rho s (mean (rotation a c t U) l) (V l))*
    (∑l,centerScore s (mean (rotation a c t U) l) (meanDifferential (rotation a c t U)
      (tangent a c (rotation a c t U)) l) (V l))=_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have he:=Finset.prod_erase_mul (s:=univ) (fun k=>rho s (mean (rotation a c t U) k) (V k)) (Finset.mem_univ l)
  simp only [smul_eq_mul]
  nlinarith only [congrArg (fun x : ℝ=>x*centerScore s (mean (rotation a c t U) l)
    (meanDifferential (rotation a c t U) (tangent a c (rotation a c t U)) l) (V l)) he]

theorem inputScore_is_log_derivative (n : ℕ) (s : ℝ) (V : Field n)
    (a : Link 4 (doubleIndex n)→Frame) (c : Link 4 (doubleIndex n)→ℝ) (U : Field (doubleIndex n)) :
    HasDerivAt (fun t=>Real.log (rowWeight n s V (rotation a c t U))) (inputScore n s V a c U) 0 :=by
  have h:=(hasDerivAt_rowWeight n s V a c U 0).log (rowWeight_pos n s V (rotation a c 0 U)).ne'
  simpa only [rotation_zero,mul_div_cancel_left₀ _ (rowWeight_pos n s V U).ne'] using h

end Mettapedia.QuantumTheory.YangMills.WilsonKernelInputResponse
