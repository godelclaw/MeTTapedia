/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.MaxwellAveragedGap
/-!
# Physical Maxwell regularity and rooted coordinate charts

Periodic curl integration by parts and the adjoint of the complete-cell
average give an exact quadratic completion. Its coefficient four is the
Wilson Gaussian calibration. The common-endpoint block is the raw average
of the coordinate-path rooted field; its rooted conditional gap makes the
minimizer unique in that gauge. The cost used here is twice the leading
Wilson/kernel action divided by beta: curl energy plus four mismatch mass.

On the coarse side-three and fine side-six four-dimensional tori, put
f=(0,1,0), g=(1,3,7,7,3,1)/22, and

  V_0(x)=sum_(nu=1..3) f(x_nu), V_mu=0 for mu!=0.

The explicit field `fine` is the unique rooted conditional minimizer.
Its coarse plaquette curls are at most one, and its fine curls at most
2/11. At the specified direction-zero link its difference from the odd-link
reference lift is -12/11. Scaling gives the same separation at every
positive physical regularity threshold. Thus a physical regular sector
cannot be identified with the coordinate half-chart around that lift.
Integer stencil certificates use kernel reduction, without native_decide.

This example does not impose a kernel-deviation cutoff. A separate exact
rational script checks a smoother coarse-side-twelve field: fine curvature
47/194, mean-kernel mismatch 36/97, and root displacement 159/194, relative
to unit coarse curvature. That larger calculation is not a Lean premise.

These are quadratic statements. A local centered chart, its source-induced
minimum shift, regional partitions, physical cutoffs and Haar corrections
remain explicit nonlinear obligations. No conditional entropy estimate,
full-Haar curvature reserve or generated-history induction follows here.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
open Finset
namespace Mettapedia.QuantumTheory.YangMills.MaxwellRootChartCalibration
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock

def profile (x : ZMod 6) : ℤ :=
  if x.val=0 then 1 else if x.val=1 then 3 else if x.val=2 then 7 else
  if x.val=3 then 7 else if x.val=4 then 3 else 1

def evenProfile (x : ZMod 6) : ℤ := profile ((2*(x.val/2) : ℕ) : ZMod 6)
def nextEvenProfile (x : ZMod 6) : ℤ := profile ((2*(x.val/2)+2 : ℕ) : ZMod 6)
def sign (x : ZMod 6) : ℤ := if x.val%2=0 then -1 else 1

def numerator (l : Link 4 3) : ℤ :=
  if l.2=0 then (∑i : Fin 3,(profile (l.1 i.succ)+sign (l.1 0)*evenProfile (l.1 i.succ)))
  else if (l.1 l.2).val%2=0 then 0 else
    -sign (l.1 0)*((nextEvenProfile (l.1 l.2)-evenProfile (l.1 l.2))/2)

def coarse (l : Link 4 0) : ℤ :=
  if l.2=0 then (∑i : Fin 3,(if (l.1 i.succ).val=1 then 1 else 0)) else 0

def blockNumerator (l : Link 4 0) : ℤ :=
  if l.2=0 then (∑i : Fin 3,(if (l.1 i.succ).val=1 then 14 else 4)) else 0

def force (l : Link 4 3) : ℤ :=
  if l.2=0 then (∑i : Fin 3,(if (l.1 i.succ).val/2=1 then -8 else 4)) else 0

def curlAdj (A : Link 4 3→ℤ) (l : Link 4 3) : ℤ :=
  ∑ν : Fin 4,(curlAt A l.1 l.2 ν-curlAt A (l.1-step ν) l.2 ν)

lemma vector_cases {k : ℕ} {P : Site 4 k→Prop}
    (h : ∀a b c d,P ![a,b,c,d]) (x : Site 4 k) : P x := by
  have he : ![x 0,x 1,x 2,x 3]=x:=by ext i;fin_cases i <;> rfl
  rw [←he]
  exact h _ _ _ _

lemma coarse_curvature_certificate :
    ∀x : Site 4 0,∀μ ν : Fin 4, |curlAt coarse x μ ν|≤1 := by
  have h : ∀a b c d : ZMod 3,∀μ ν : Fin 4,|curlAt coarse ![a,b,c,d] μ ν|≤1:=by decide
  exact vector_cases h

def curlFormula (x : Site 4 3) (μ ν : Fin 4) : ℤ :=
  if μ=0 then (if ν=0 then 0 else profile (x ν)-profile (x ν+1))
  else if ν=0 then -(profile (x μ)-profile (x μ+1)) else 0

lemma curl_formula_certificate : ∀x : Site 4 3,∀μ ν : Fin 4,
    curlAt numerator x μ ν=curlFormula x μ ν := by
  have h : ∀a b c d : ZMod 6,∀μ ν : Fin 4,
    curlAt numerator ![a,b,c,d] μ ν=curlFormula ![a,b,c,d] μ ν:=by decide
  exact vector_cases h

lemma scalar_laplacian : ∀z : ZMod 6,
    2*(2*profile z-profile (z+1)-profile (z-1))+
      (if z.val/2=1 then -8 else 4)=0 := by decide

lemma scalar_curvature : ∀z : ZMod 6,|profile z-profile (z+1)|≤4 := by decide

private lemma stationarity_of_formula
    (hformula : ∀x : Site 4 3,∀μ ν : Fin 4,curlAt numerator x μ ν=curlFormula x μ ν) :
    ∀l : Link 4 3,2*curlAdj numerator l+force l=0 := by
  rintro ⟨x,μ⟩
  fin_cases μ <;>
    simp only [curlAdj,hformula,curlFormula,force,Fin.sum_univ_succ,Fin.sum_univ_zero,
      add_zero,Fin.reduceSucc,Pi.sub_apply,step]
  all_goals norm_num [Fin.ext_iff]
  have h1:=scalar_laplacian (x 1)
  have h2:=scalar_laplacian (x 2)
  have h3:=scalar_laplacian (x 3)
  linear_combination h1+h2+h3

private lemma fine_curvature_of_formula
    (hformula : ∀x : Site 4 3,∀μ ν : Fin 4,curlAt numerator x μ ν=curlFormula x μ ν) :
    ∀x : Site 4 3,∀μ ν : Fin 4, |curlAt numerator x μ ν|≤4 := by
  intro x μ ν
  rw [hformula]
  unfold curlFormula
  split_ifs
  all_goals first | exact scalar_curvature _ | simpa only [abs_neg] using scalar_curvature (x μ) | norm_num

lemma stationarity_certificate : ∀l : Link 4 3,2*curlAdj numerator l+force l=0 :=
  stationarity_of_formula curl_formula_certificate
lemma fine_curvature_certificate : ∀x : Site 4 3,∀μ ν : Fin 4,|curlAt numerator x μ ν|≤4 :=
  fine_curvature_of_formula curl_formula_certificate

lemma block_certificate : ∀l : Link 4 0,
    (∑ε : MaxwellAveragedBlock.Cell 4,
      (numerator (MaxwellAveragedBlock.cellPoint (n:=0) l.1 ε,l.2)+
      numerator (MaxwellAveragedBlock.cellPoint (n:=0) l.1 ε+step l.2,l.2)))=16*blockNumerator l := by
  have h : ∀a b c d : ZMod 3,∀μ : Fin 4,
    (∑ε : MaxwellAveragedBlock.Cell 4,
      (numerator (MaxwellAveragedBlock.cellPoint (n:=0) ![a,b,c,d] ε,μ)+
      numerator (MaxwellAveragedBlock.cellPoint (n:=0) ![a,b,c,d] ε+step μ,μ)))=16*blockNumerator (![a,b,c,d],μ):=by decide
  intro l
  have he : ![l.1 0,l.1 1,l.1 2,l.1 3]=l.1:=by ext i;fin_cases i <;> rfl
  simpa only [he] using h (l.1 0) (l.1 1) (l.1 2) (l.1 3) l.2

lemma gauge_certificate : ∀x : Site 4 3,gaugePotential (n:=0) numerator x=0 := by
  have h : ∀a b c d : ZMod 6,gaugePotential (n:=0) numerator ![a,b,c,d]=0:=by decide
  exact vector_cases h

def errorNumerator (l : Link 4 0) : ℤ := blockNumerator l-22*coarse l
lemma error_certificate : ∀l : Link 4 3,errorNumerator (halfLink (n:=0) l)+
    errorNumerator (halfLink (n:=0) (l.1-step l.2,l.2))=2*force l := by
  have h : ∀a b c d : ZMod 6,∀μ : Fin 4,
      errorNumerator (halfLink (n:=0) (![a,b,c,d],μ))+
      errorNumerator (halfLink (n:=0) ((![a,b,c,d]:Site 4 3)-step μ,μ))=
      2*force (![a,b,c,d],μ) := by decide
  intro l
  have he : ![l.1 0,l.1 1,l.1 2,l.1 3]=l.1:=by ext i;fin_cases i <;> rfl
  simpa only [he] using h (l.1 0) (l.1 1) (l.1 2) (l.1 3) l.2
noncomputable section
open scoped Classical
variable {n : ℕ}


lemma shifted_pairing (F G : Site 4 n→ℝ) (t : Site 4 n) :
    (∑x,F x*G (x+t))=∑x,F (x-t)*G x := by
  have h:=Equiv.sum_comp (Equiv.addRight t) (fun x=>F (x-t)*G x)
  change (∑x,F ((x+t)-t)*G (x+t))=_ at h
  simpa only [add_sub_cancel_right] using h

lemma curl_antisymmetric (A : Link 4 n→ℝ) (x : Site 4 n) (μ ν : Fin 4) :
    curlAt A x μ ν = -curlAt A x ν μ := by unfold curlAt;ring
lemma curl_diagonal (A : Link 4 n→ℝ) (x : Site 4 n) (μ : Fin 4) :
    curlAt A x μ μ=0 := by unfold curlAt;ring

def curlAdjoint (A : Link 4 n→ℝ) (l : Link 4 n) : ℝ :=
  ∑ν : Fin 4,(curlAt A l.1 l.2 ν-curlAt A (l.1-step ν) l.2 ν)

lemma plane_pairing (A B : Link 4 n→ℝ) (μ ν : Fin 4) :
    (∑x,curlAt A x μ ν*curlAt B x μ ν)=
      (∑x,B (x,μ)*(curlAt A x μ ν-curlAt A (x-step ν) μ ν))-
      ∑x,B (x,ν)*(curlAt A x μ ν-curlAt A (x-step μ) μ ν) := by
  let F:=fun x=>curlAt A x μ ν
  have hμ:=shifted_pairing F (fun x=>B (x,ν)) (step μ)
  have hν:=shifted_pairing F (fun x=>B (x,μ)) (step ν)
  change (∑x,F x*(B (x,μ)+B (x+step μ,ν)-B (x+step ν,μ)-B (x,ν)))=_
  simp_rw [mul_sub,mul_add]
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,hμ,hν]
  rw [sum_sub_distrib,sum_sub_distrib]
  simp only [mul_comm]
  ring

lemma curl_pairing (A B : Link 4 n→ℝ) :
    (∑p : Plaquette 4 n,curl A p*curl B p)=∑l : Link 4 n,B l*curlAdjoint A l := by
  rw [Fintype.sum_prod_type]
  simp only [curl]
  rw [sum_comm]
  rw [PathBlock.sum_plane_four]
  simp only [plane_pairing]
  rw [Fintype.sum_prod_type]
  simp only [curlAdjoint,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Fin.reduceSucc,
    curl_diagonal,sub_self,mul_zero,zero_add,add_zero,mul_add]
  simp_rw [show ∀x : Site 4 n,curlAt A x 1 0 = -curlAt A x 0 1 from fun x=>curl_antisymmetric A x 1 0,
    show ∀x : Site 4 n,curlAt A x 2 0 = -curlAt A x 0 2 from fun x=>curl_antisymmetric A x 2 0,
    show ∀x : Site 4 n,curlAt A x 3 0 = -curlAt A x 0 3 from fun x=>curl_antisymmetric A x 3 0,
    show ∀x : Site 4 n,curlAt A x 2 1 = -curlAt A x 1 2 from fun x=>curl_antisymmetric A x 2 1,
    show ∀x : Site 4 n,curlAt A x 3 1 = -curlAt A x 1 3 from fun x=>curl_antisymmetric A x 3 1,
    show ∀x : Site 4 n,curlAt A x 3 2 = -curlAt A x 2 3 from fun x=>curl_antisymmetric A x 3 2]
  simp_rw [show ∀a b : ℝ,-a - -b= -(a-b) by intros;ring,mul_neg,sum_add_distrib,sum_neg_distrib]
  ring

lemma block_pairing (E : Link 4 n→ℝ) (A : Link 4 (doubleIndex n)→ℝ) :
    (∑l : Link 4 n,E l*MaxwellAveragedBlock.block A l)=
      (1/16:ℝ)*∑l : Link 4 (doubleIndex n),A l*
        (E (halfLink l)+E (halfLink (l.1-step l.2,l.2))) := by
  have hp (μ : Fin 4) :
      (∑x : Site 4 n,E (x,μ)*MaxwellAveragedBlock.block A (x,μ))=
      (1/16:ℝ)*∑y : Site 4 (doubleIndex n),A (y,μ)*
        (E (halfLink (y,μ))+E (halfLink (y-step μ,μ))) := by
    calc
      _=(1/16:ℝ)*∑y : Site 4 (doubleIndex n),
        (E (halfLink (y,μ))*A (y,μ)+E (halfLink (y,μ))*A (y+step μ,μ)) := by
          rw [←MaxwellAveragedBlock.sum_cells]
          simp only [MaxwellAveragedBlock.halfLink_cellPoint,MaxwellAveragedBlock.block]
          simp only [mul_left_comm (E _) (1/16:ℝ),←mul_sum]
          simp only [mul_sum,mul_add]
      _=_:=by
        have hshift:=shifted_pairing (fun y : Site 4 (doubleIndex n)=>E (halfLink (y,μ)))
          (fun y=>A (y,μ)) (step μ)
        simp_rw [sum_add_distrib,mul_add]
        rw [hshift]
        simp only [sum_add_distrib,mul_add,mul_comm]
  rw [Fintype.sum_prod_type,sum_comm]
  simp_rw [hp,←mul_sum]
  rw [Fintype.sum_prod_type,sum_comm]


lemma energy_add (A B : Link 4 n→ℝ) :
    MaxwellAveragedBlock.energy (A+B)=MaxwellAveragedBlock.energy A+
      2*(∑p,curl A p*curl B p)+MaxwellAveragedBlock.energy B := by
  have h (p : Plaquette 4 n) : curl (A+B) p^2=curl A p^2+2*(curl A p*curl B p)+curl B p^2:=by
    simp only [curl,curlAt,Pi.add_apply]
    ring
  simp only [MaxwellAveragedBlock.energy,h,sum_add_distrib,←mul_sum]

lemma mass_add (A B : Link 4 n→ℝ) :
    MaxwellAveragedGap.mass (A+B)=MaxwellAveragedGap.mass A+
      2*(∑l,A l*B l)+MaxwellAveragedGap.mass B := by
  have h (l : Link 4 n) : (A l+B l)^2=A l^2+2*(A l*B l)+B l^2:=by ring
  simp only [MaxwellAveragedGap.mass,Pi.add_apply,h,sum_add_distrib,←mul_sum]

def softCost (V : Link 4 n→ℝ) (A : Link 4 (doubleIndex n)→ℝ) : ℝ :=
  MaxwellAveragedBlock.energy A+4*MaxwellAveragedGap.mass (MaxwellAveragedBlock.block A-V)

lemma softCost_add (V : Link 4 n→ℝ) (A B : Link 4 (doubleIndex n)→ℝ) :
    softCost V (A+B)=softCost V A+
      2*((∑p,curl A p*curl B p)+4*(∑l,(MaxwellAveragedBlock.block A l-V l)*MaxwellAveragedBlock.block B l))+
      MaxwellAveragedBlock.energy B+4*MaxwellAveragedGap.mass (MaxwellAveragedBlock.block B) := by
  have he : MaxwellAveragedBlock.block (A+B)-V=
      (MaxwellAveragedBlock.block A-V)+MaxwellAveragedBlock.block B:=by
    rw [MaxwellAveragedAnchors.block_add]
    abel
  unfold softCost
  rw [energy_add,he,mass_add]
  simp only [Pi.sub_apply]
  ring

lemma softCost_difference (V : Link 4 n→ℝ) (A : Link 4 (doubleIndex n)→ℝ)
    (hstat : ∀l : Link 4 (doubleIndex n),curlAdjoint A l+(1/4:ℝ)*
      ((MaxwellAveragedBlock.block A-V) (halfLink l)+
        (MaxwellAveragedBlock.block A-V) (halfLink (l.1-step l.2,l.2)))=0)
    (B : Link 4 (doubleIndex n)→ℝ) : softCost V B=softCost V A+
      MaxwellAveragedBlock.energy (B-A)+4*MaxwellAveragedGap.mass (MaxwellAveragedBlock.block (B-A)) := by
  let D:=B-A
  have he : A+D=B:=by dsimp only [D];abel
  have ho : (∑p,curl A p*curl D p)+
      4*(∑l,(MaxwellAveragedBlock.block A l-V l)*MaxwellAveragedBlock.block D l)=0 := by
    rw [curl_pairing]
    change (∑l : Link 4 (doubleIndex n),D l*curlAdjoint A l)+
      4*(∑l : Link 4 n,(MaxwellAveragedBlock.block A-V) l*MaxwellAveragedBlock.block D l)=0
    rw [block_pairing]
    have he : (∑l : Link 4 (doubleIndex n),D l*curlAdjoint A l)+
        4*((1/16:ℝ)*∑l : Link 4 (doubleIndex n),D l*
          ((MaxwellAveragedBlock.block A-V) (halfLink l)+
            (MaxwellAveragedBlock.block A-V) (halfLink (l.1-step l.2,l.2))))=
        ∑l : Link 4 (doubleIndex n),D l*(curlAdjoint A l+(1/4:ℝ)*
          ((MaxwellAveragedBlock.block A-V) (halfLink l)+
            (MaxwellAveragedBlock.block A-V) (halfLink (l.1-step l.2,l.2)))) := by
      simp only [mul_add,mul_left_comm (D _) (1/4:ℝ),sum_add_distrib,←mul_sum]
      ring
    rw [he]
    simp only [hstat,mul_zero,sum_const_zero]
  change softCost V B=softCost V A+MaxwellAveragedBlock.energy D+
    4*MaxwellAveragedGap.mass (MaxwellAveragedBlock.block D)
  conv_lhs => rw [←he,softCost_add,ho,mul_zero,add_zero]

lemma softCost_minimum (V : Link 4 n→ℝ) (A : Link 4 (doubleIndex n)→ℝ)
    (hstat : ∀l : Link 4 (doubleIndex n),curlAdjoint A l+(1/4:ℝ)*
      ((MaxwellAveragedBlock.block A-V) (halfLink l)+
        (MaxwellAveragedBlock.block A-V) (halfLink (l.1-step l.2,l.2)))=0)
    (B : Link 4 (doubleIndex n)→ℝ) : softCost V A≤softCost V B := by
  rw [softCost_difference V A hstat B]
  linarith [MaxwellAveragedBlock.energy_nonneg (B-A),
    MaxwellAveragedGap.mass_nonneg (MaxwellAveragedBlock.block (B-A))]

lemma gaugePotential_sub (A B : Link 4 (doubleIndex n)→ℝ) :
    gaugePotential (A-B)=gaugePotential A-gaugePotential B := by
  ext x
  simp only [gaugePotential,Pi.sub_apply]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro μ _
  split_ifs <;> ring

lemma rooted_sub (A B : Link 4 (doubleIndex n)→ℝ) :
    MaxwellAveragedGap.rooted (A-B)=MaxwellAveragedGap.rooted A-MaxwellAveragedGap.rooted B := by
  ext l
  simp only [MaxwellAveragedGap.rooted,gaugePotential_sub,Pi.sub_apply,gradient]
  ring

lemma softCost_unique (V : Link 4 n→ℝ) (A B : Link 4 (doubleIndex n)→ℝ)
    (hA : MaxwellAveragedGap.rooted A=A) (hB : MaxwellAveragedGap.rooted B=B)
    (hcost : softCost V B=softCost V A+MaxwellAveragedBlock.energy (B-A)+
      4*MaxwellAveragedGap.mass (MaxwellAveragedBlock.block (B-A)))
    (hle : softCost V B≤softCost V A) : B=A := by
  let D:=B-A
  have hc : MaxwellAveragedBlock.energy D≤0:=by
    change softCost V B=softCost V A+MaxwellAveragedBlock.energy D+
      4*MaxwellAveragedGap.mass (MaxwellAveragedBlock.block D) at hcost
    linarith [MaxwellAveragedGap.mass_nonneg (MaxwellAveragedBlock.block D)]
  have hm : MaxwellAveragedGap.mass (MaxwellAveragedBlock.block D)≤0:=by
    change softCost V B=softCost V A+MaxwellAveragedBlock.energy D+
      4*MaxwellAveragedGap.mass (MaxwellAveragedBlock.block D) at hcost
    linarith [MaxwellAveragedBlock.energy_nonneg D]
  have hr : MaxwellAveragedGap.rooted D=D:=by dsimp only [D];rw [rooted_sub,hA,hB]
  have hg:=MaxwellAveragedGap.mass_rooted_le (n:=n) D
  rw [hr,MaxwellAveragedGap.block,hr] at hg
  change MaxwellAveragedGap.mass D≤40960*MaxwellAveragedBlock.energy D+
    32*MaxwellAveragedGap.mass (MaxwellAveragedBlock.block D) at hg
  have hmass : MaxwellAveragedGap.mass D≤0:=by linarith
  ext l
  have hl : (D l)^2≤MaxwellAveragedGap.mass D:=single_le_sum (fun i _=>sq_nonneg (D i)) (mem_univ l)
  have hz : D l=0:=by nlinarith [sq_nonneg (D l)]
  change B l-A l=0 at hz
  linarith



def fine (l : Link 4 3) : ℝ := (numerator l:ℝ)/22
def retained (l : Link 4 0) : ℝ := (coarse l:ℝ)

lemma fine_curl (x : Site 4 3) (μ ν : Fin 4) :
    curlAt fine x μ ν=((curlAt numerator x μ ν:ℤ):ℝ)/22 := by
  simp only [curlAt,fine,Int.cast_sub,Int.cast_add]
  ring

lemma fine_adjoint (l : Link 4 3) : curlAdjoint fine l=(curlAdj numerator l:ℝ)/22 := by
  simp only [curlAdjoint,curlAdj,Int.cast_sum,Int.cast_sub,fine_curl,sum_div]
  apply sum_congr rfl
  intro ν _
  ring

lemma fine_block
    (hc : ∀l : Link 4 0,
      (∑ε : MaxwellAveragedBlock.Cell 4,
        (numerator (MaxwellAveragedBlock.cellPoint (n:=0) l.1 ε,l.2)+
        numerator (MaxwellAveragedBlock.cellPoint (n:=0) l.1 ε+step l.2,l.2)))=16*blockNumerator l)
    (l : Link 4 0) : MaxwellAveragedBlock.block (n:=0) fine l=(blockNumerator l:ℝ)/22 := by
  have h : (∑ε : MaxwellAveragedBlock.Cell 4,
      ((numerator (MaxwellAveragedBlock.cellPoint (n:=0) l.1 ε,l.2):ℝ)+
      numerator (MaxwellAveragedBlock.cellPoint (n:=0) l.1 ε+step l.2,l.2)))=
      16*(blockNumerator l:ℝ) := by exact_mod_cast hc l
  unfold MaxwellAveragedBlock.block fine
  simp_rw [←add_div,←sum_div]
  rw [h]
  ring

lemma fine_error
    (hc : ∀l : Link 4 0,
      (∑ε : MaxwellAveragedBlock.Cell 4,
        (numerator (MaxwellAveragedBlock.cellPoint (n:=0) l.1 ε,l.2)+
        numerator (MaxwellAveragedBlock.cellPoint (n:=0) l.1 ε+step l.2,l.2)))=16*blockNumerator l)
    (l : Link 4 0) : (MaxwellAveragedBlock.block (n:=0) fine-retained) l=(errorNumerator l:ℝ)/22 := by
  rw [Pi.sub_apply,fine_block hc]
  simp only [errorNumerator,retained,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  ring

lemma fine_stationarity (l : Link 4 3) : curlAdjoint fine l+(1/4:ℝ)*
    ((MaxwellAveragedBlock.block (n:=0) fine-retained) (halfLink (n:=0) l)+
      (MaxwellAveragedBlock.block (n:=0) fine-retained) (halfLink (n:=0) (l.1-step l.2,l.2)))=0 := by
  rw [fine_adjoint,fine_error block_certificate,fine_error block_certificate]
  have hs : 2*(curlAdj numerator l:ℝ)+(force l:ℝ)=0:=by exact_mod_cast stationarity_certificate l
  have he : (errorNumerator (halfLink (n:=0) l):ℝ)+
      errorNumerator (halfLink (n:=0) (l.1-step l.2,l.2))=2*(force l:ℝ):=by exact_mod_cast error_certificate l
  linear_combination hs/44+he/88

lemma fine_minimum (B : Link 4 3→ℝ) : softCost retained fine≤softCost retained B :=
  softCost_minimum retained fine fine_stationarity B

private lemma fine_gauge_of_certificate
    (hg : ∀x : Site 4 3,gaugePotential (n:=0) numerator x=0) :
    ∀x : Site 4 3,gaugePotential (n:=0) fine x=0 := by
  intro x
  have h : gaugePotential (n:=0) fine x=((gaugePotential (n:=0) numerator x:ℤ):ℝ)/22 := by
    simp only [gaugePotential,Int.cast_sum,sum_div]
    apply sum_congr rfl
    intro μ _
    split_ifs <;> simp only [fine,Int.cast_zero,zero_div]
  rw [h,hg,Int.cast_zero,zero_div]

private lemma fine_rooted_of_certificate
    (hg : ∀x : Site 4 3,gaugePotential (n:=0) numerator x=0) :
    MaxwellAveragedGap.rooted (n:=0) fine=fine := by
  ext l
  simp only [MaxwellAveragedGap.rooted,Pi.sub_apply,gradient,fine_gauge_of_certificate hg,sub_self,sub_zero]


lemma energy_rooted (B : Link 4 (doubleIndex n)→ℝ) :
    MaxwellAveragedBlock.energy (MaxwellAveragedGap.rooted B)=MaxwellAveragedBlock.energy B := by
  have he : MaxwellAveragedGap.rooted B=B+gradient (-gaugePotential B):=by
    ext l
    simp only [MaxwellAveragedGap.rooted,Pi.sub_apply,Pi.add_apply,gradient,Pi.neg_apply]
    ring
  rw [he,MaxwellAveragedBlock.energy_add_gradient]

def conditionalCost (V : Link 4 n→ℝ) (B : Link 4 (doubleIndex n)→ℝ) : ℝ :=
  MaxwellAveragedBlock.energy B+4*MaxwellAveragedGap.mass (MaxwellAveragedGap.block B-V)

lemma conditionalCost_rooted (V : Link 4 n→ℝ) (B : Link 4 (doubleIndex n)→ℝ) :
    conditionalCost V B=softCost V (MaxwellAveragedGap.rooted B) := by
  unfold conditionalCost softCost MaxwellAveragedGap.block
  rw [energy_rooted]

def witness : Link 4 3 := (![1,3,3,3],0)

lemma witness_value : fine witness-MaxwellAveragedBlock.lift (n:=0) retained witness= -12/11 := by
  have hn : numerator witness=42:=by decide
  have hc : coarse (halfLink (n:=0) witness)=3:=by decide
  have hp : (witness.1 witness.2).val%2=1:=by decide
  change (numerator witness:ℝ)/22-(if (witness.1 witness.2).val%2=1 then
    (coarse (halfLink (n:=0) witness):ℝ) else 0)= -12/11
  rw [hn,ite_eq_left hp,hc]
  norm_num


lemma fine_gauge : ∀x : Site 4 3,gaugePotential (n:=0) fine x=0 :=
  fine_gauge_of_certificate gauge_certificate
lemma fine_rooted : MaxwellAveragedGap.rooted (n:=0) fine=fine :=
  fine_rooted_of_certificate gauge_certificate

theorem conditional_minimum (B : Link 4 3→ℝ) :
    conditionalCost retained fine≤conditionalCost retained B := by
  rw [conditionalCost_rooted,conditionalCost_rooted,fine_rooted]
  exact fine_minimum (MaxwellAveragedGap.rooted (n:=0) B)

theorem conditional_minimum_unique (B : Link 4 3→ℝ)
    (hB : MaxwellAveragedGap.rooted (n:=0) B=B)
    (hmin : conditionalCost retained B≤conditionalCost retained fine) : B=fine := by
  apply softCost_unique retained fine B fine_rooted hB
    (softCost_difference retained fine fine_stationarity B)
  simpa only [conditionalCost_rooted,fine_rooted,hB] using hmin

lemma retained_curvature (x : Site 4 0) (μ ν : Fin 4) : |curlAt retained x μ ν|≤1 := by
  have he : curlAt retained x μ ν=((curlAt coarse x μ ν:ℤ):ℝ):=by
    simp only [curlAt,retained,Int.cast_add,Int.cast_sub]
  rw [he]
  exact_mod_cast coarse_curvature_certificate x μ ν

lemma fine_curvature (x : Site 4 3) (μ ν : Fin 4) : |curlAt fine x μ ν|≤2/11 := by
  have h : |((curlAt numerator x μ ν:ℤ):ℝ)|≤4:=by exact_mod_cast fine_curvature_certificate x μ ν
  rw [fine_curl,abs_div,show |(22:ℝ)|=22 by norm_num]
  exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤22)).trans (by norm_num)

theorem not_half_chart : ¬∀l : Link 4 3,
    |fine l-MaxwellAveragedBlock.lift (n:=0) retained l|≤1/2 := by
  intro h
  have hw:=h witness
  rw [witness_value] at hw
  norm_num at hw

lemma curl_smul (t : ℝ) (A : Link 4 n→ℝ) (x : Site 4 n) (μ ν : Fin 4) :
    curlAt (t•A) x μ ν=t*curlAt A x μ ν := by
  simp only [curlAt,Pi.smul_apply,smul_eq_mul]
  ring
lemma block_smul (t : ℝ) (A : Link 4 (doubleIndex n)→ℝ) :
    MaxwellAveragedBlock.block (t•A)=t•MaxwellAveragedBlock.block A := by
  ext l
  simp only [MaxwellAveragedBlock.block,Pi.smul_apply,smul_eq_mul]
  simp_rw [←mul_add,←mul_sum]
  ring
lemma gaugePotential_smul (t : ℝ) (A : Link 4 (doubleIndex n)→ℝ) :
    gaugePotential (t•A)=t•gaugePotential A := by
  ext x
  simp only [gaugePotential,Pi.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro μ _
  split_ifs <;> ring
lemma rooted_smul (t : ℝ) (A : Link 4 (doubleIndex n)→ℝ) :
    MaxwellAveragedGap.rooted (t•A)=t•MaxwellAveragedGap.rooted A := by
  ext l
  simp only [MaxwellAveragedGap.rooted,gaugePotential_smul,Pi.smul_apply,Pi.sub_apply,gradient,smul_eq_mul]
  ring
lemma energy_smul (t : ℝ) (A : Link 4 n→ℝ) :
    MaxwellAveragedBlock.energy (t•A)=t^2*MaxwellAveragedBlock.energy A := by
  simp only [MaxwellAveragedBlock.energy,curl,curl_smul,mul_pow,mul_sum]
lemma mass_smul (t : ℝ) (A : Link 4 n→ℝ) :
    MaxwellAveragedGap.mass (t•A)=t^2*MaxwellAveragedGap.mass A := by
  simp only [MaxwellAveragedGap.mass,Pi.smul_apply,smul_eq_mul,mul_pow,mul_sum]
lemma conditionalCost_smul (t : ℝ) (V : Link 4 n→ℝ) (A : Link 4 (doubleIndex n)→ℝ) :
    conditionalCost (t•V) (t•A)=t^2*conditionalCost V A := by
  have he : MaxwellAveragedGap.block (t•A)-(t•V)=t•(MaxwellAveragedGap.block A-V):=by
    simp only [MaxwellAveragedGap.block,rooted_smul,block_smul,smul_sub]
  unfold conditionalCost
  rw [energy_smul,he,mass_smul]
  ring
lemma lift_smul (t : ℝ) (V : Link 4 n→ℝ) :
    MaxwellAveragedBlock.lift (t•V)=t•MaxwellAveragedBlock.lift V := by
  ext l
  simp only [MaxwellAveragedBlock.lift,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> ring

lemma scaled_minimum (V : Link 4 n→ℝ) (A : Link 4 (doubleIndex n)→ℝ)
    (hmin : ∀B,conditionalCost V A≤conditionalCost V B)
    {t : ℝ} (ht : 0<t) (B : Link 4 (doubleIndex n)→ℝ) :
    conditionalCost (t•V) (t•A)≤conditionalCost (t•V) B := by
  have h:=mul_le_mul_of_nonneg_left (hmin (t⁻¹•B)) (sq_nonneg t)
  rw [←conditionalCost_smul,←conditionalCost_smul,smul_smul,mul_inv_cancel₀ ht.ne',one_smul] at h
  exact h

/-- At arbitrarily small physical curvature, a rooted conditional minimizer
can lie outside the coordinate half-chart around the odd-link lift. -/
theorem regular_minimum_outside_half_chart {θ : ℝ} (hθ : 0<θ) :
    ∃V : Link 4 0→ℝ,∃A : Link 4 3→ℝ,
      (∀x : Site 4 0,∀μ ν : Fin 4,|curlAt V x μ ν|≤θ) ∧
      (∀x : Site 4 3,∀μ ν : Fin 4,|curlAt A x μ ν|≤(2/11:ℝ)*θ) ∧
      MaxwellAveragedGap.rooted (n:=0) A=A ∧
      (∀B : Link 4 3→ℝ,conditionalCost V A≤conditionalCost V B) ∧
      (∃l : Link 4 3,θ/2 < |A l-MaxwellAveragedBlock.lift (n:=0) V l|) := by
  refine ⟨θ•retained,θ•fine,?_,?_,?_,?_,?_⟩
  · intro x μ ν
    rw [curl_smul,abs_mul,abs_of_pos hθ]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (retained_curvature x μ ν) hθ.le
  · intro x μ ν
    rw [curl_smul,abs_mul,abs_of_pos hθ,mul_comm (2/11:ℝ) θ]
    exact mul_le_mul_of_nonneg_left (fine_curvature x μ ν) hθ.le
  · rw [rooted_smul,fine_rooted]
  · intro B
    exact scaled_minimum retained fine conditional_minimum hθ B
  · refine ⟨witness,?_⟩
    rw [lift_smul]
    change θ/2 < |θ*fine witness-θ*MaxwellAveragedBlock.lift (n:=0) retained witness|
    rw [←mul_sub,witness_value,abs_mul,abs_of_pos hθ]
    norm_num
    linarith

end
end Mettapedia.QuantumTheory.YangMills.MaxwellRootChartCalibration
