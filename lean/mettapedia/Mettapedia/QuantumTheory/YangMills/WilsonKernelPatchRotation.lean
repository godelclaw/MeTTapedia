/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKernelGaugeOrbit

/-!
# Connected pinned rotations in the Wilson law

The patch contains the outgoing rows incident to its rotating cells,
including the rows between two rotating cells. The exterior rotations
are fixed. A single transverse pin per site bounds the ambient
Dirichlet energy, and the actual angular minimum bounds the multiplier
correction on the unit quaternions. This gives a Haar comparison for
the integral above the minimum with all row normalizers retained.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Finset Set Filter MeasureTheory
open scoped Classical Quaternion InnerProductSpace Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonKernelPatchRotation
open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonAveragedBlock SU2WilsonAveragedPaths
open SU2WilsonBlockIntegration.Thermal (laplace laplace_pos laplace_le_ratio_pow_mul)

variable {n : ℕ}

abbrev Patch (n : ℕ) := Finset (Site 4 n)
abbrev Spins (D : Patch n) := (x : D) → SU2

def head (l : Link 4 n) : Site 4 n := l.1 + step l.2

lemma tail_ne_head (l : Link 4 n) : l.1 ≠ head l := by
  intro h
  have ht : step (n:=n) l.2=0 :=
    add_left_cancel (by simpa only [add_zero,head] using h.symm)
  have hmod : (1:ZMod (n+3))=0 := by
    simpa only [step,ite_true,Pi.zero_apply] using congrFun ht l.2
  let _ : Fact (1<n+3) := ⟨by omega⟩
  exact one_ne_zero hmod

/-- Every edge incident to a rotating site, including internal edges. -/
def incidentRows (D : Patch n) : Finset (Link 4 n) :=
  univ.filter (fun l => l.1∈D ∨ head l∈D)

@[simp] lemma mem_incidentRows (D : Patch n) (l : Link 4 n) :
    l∈incidentRows D ↔ l.1∈D ∨ head l∈D := by simp [incidentRows]

/-- Exterior gauge values are fixed at the identity. Their original
retained and incoming fields remain in every incident row. -/
def extendSpin (D : Patch n) (u : Spins D) (x : Site 4 n) : SU2 :=
  if hx : x∈D then u ⟨x,hx⟩ else 1

@[simp] lemma extendSpin_mem (D : Patch n) (u : Spins D) {x : Site 4 n} (hx : x∈D) :
    extendSpin D u x=u ⟨x,hx⟩ := by simp [extendSpin,hx]

@[simp] lemma extendSpin_out (D : Patch n) (u : Spins D) {x : Site 4 n} (hx : x∉D) :
    extendSpin D u x=1 := by simp [extendSpin,hx]

@[fun_prop] lemma continuous_extendSpin (D : Patch n) (x : Site 4 n) :
    Continuous (fun u : Spins D => extendSpin D u x) := by
  by_cases hx : x∈D
  · simpa only [extendSpin_mem D _ hx] using (continuous_apply (⟨x,hx⟩ : D) :
      Continuous (fun u : Spins D=>u ⟨x,hx⟩))
  · simp only [extendSpin_out D _ hx]
    exact continuous_const

def spinPoint (D : Patch n) (u : Spins D) (x : Site 4 n) : ℍ :=
  quaternion (extendSpin D u x)

@[fun_prop] lemma continuous_spinPoint (D : Patch n) (x : Site 4 n) :
    Continuous (fun u : Spins D => spinPoint D u x) := by
  unfold spinPoint
  fun_prop

private lemma norm_spinPoint (D : Patch n) (u : Spins D) (x : Site 4 n) :
    ‖spinPoint D u x‖=1 := norm_quaternion _

/-- Actual row transport with the mean's radius included. This form has
no division by a mean norm. -/
def transport (V : Field n) (M : Link 4 n → ℍ) (l : Link 4 n) (a : ℍ) : ℍ :=
  quaternion (V l)⁻¹*a*M l

private def transportBack (V : Field n) (M : Link 4 n → ℍ) (l : Link 4 n) (b : ℍ) : ℍ :=
  quaternion (V l)*b*star (M l)

@[fun_prop] lemma continuous_transport (V : Field n) (M : Link 4 n → ℍ) (l : Link 4 n) :
    Continuous (transport V M l) := by
  have h := (continuous_id.const_mul (quaternion (V l)⁻¹)).mul_const (M l)
  exact h

private lemma transport_add (V : Field n) (M : Link 4 n → ℍ) (l : Link 4 n) (a b : ℍ) :
    transport V M l (a+b)=transport V M l a+transport V M l b := by
  simp [transport,mul_add,add_mul]

private lemma transport_zero (V : Field n) (M : Link 4 n → ℍ) (l : Link 4 n) :
    transport V M l 0=0 := by simp [transport]

private lemma norm_transport (V : Field n) (M : Link 4 n → ℍ) (l : Link 4 n) (a : ℍ) :
    ‖transport V M l a‖=‖a‖*‖M l‖ := by
  rw [transport,norm_mul,norm_mul,norm_quaternion,one_mul]

private lemma inner_transportBack (V : Field n) (M : Link 4 n → ℍ) (l : Link 4 n) (a b : ℍ) :
    ⟪b, transport V M l a⟫_ℝ=⟪a,transportBack V M l b⟫_ℝ := by
  simp only [transport,transportBack,Quaternion.inner_def,star_mul,star_star,
    SU2WilsonAveragedLinearization.quaternion_inv_star,mul_assoc]
  have h (p q : ℍ) : (p*q).re=(q*p).re := by
    simp only [Quaternion.re_mul]; ring
  rw [←Quaternion.re_star (b * (star (M l) * (star a * quaternion (V l))))]
  simp only [star_mul,star_star]
  simpa only [mul_assoc] using h (star (quaternion (V l))) (a*(M l*star b))

lemma pairing_transport (V : Field n) (M : Link 4 n → ℍ) (l : Link 4 n) (a b : SU2) :
    pairing (V l) (frame a b (M l)) = ⟪quaternion b, transport V M l (quaternion a)⟫_ℝ := by
  have h := pairing_frame a b (a⁻¹*V l*b) (M l)
  rw [show a * (a⁻¹ * V l * b) * b⁻¹=V l by group] at h
  rw [h]
  have h' := pairing_frame ((V l)⁻¹*a) (1:SU2) (a⁻¹*V l*b) (M l)
  rw [show ((V l)⁻¹*a)*(a⁻¹*V l*b)*(1:SU2)⁻¹=b by group] at h'
  simpa only [frame_apply,inv_one,quaternion_one,mul_one,quaternion_mul,transport,pairing] using h'.symm

def rowValue (V : Field n) (M : Link 4 n → ℍ) (l : Link 4 n) (X : Site 4 n → ℍ) : ℝ :=
  ⟪X (head l),transport V M l (X l.1)⟫_ℝ

/-- The full cost of rotating the patch at fixed incoming and retained
fields, with the outgoing radii included in its vacuum. -/
def angularCost (D : Patch n) (V : Field n) (M : Link 4 n → ℍ) (u : Spins D) : ℝ :=
  ∑l∈incidentRows D, (‖M l‖-rowValue V M l (spinPoint D u))

private lemma continuous_angularCost (D : Patch n) (V : Field n) (M : Link 4 n → ℍ) :
    Continuous (angularCost D V M) := by
  unfold angularCost
  apply continuous_finsetSum
  intro l _
  unfold rowValue
  fun_prop

private lemma rowValue_le (D : Patch n) (V : Field n) (M : Link 4 n → ℍ)
    (u : Spins D) (l : Link 4 n) : rowValue V M l (spinPoint D u)≤‖M l‖ := by
  unfold rowValue
  refine real_inner_le_norm _ _ |>.trans_eq ?_
  simp only [norm_transport,norm_spinPoint,one_mul]

lemma angularCost_nonneg (D : Patch n) (V : Field n) (M : Link 4 n → ℍ)
    (u : Spins D) : 0≤angularCost D V M u :=
  sum_nonneg (fun l _=>sub_nonneg.mpr (rowValue_le D V M u l))

theorem exists_angularMinimum (D : Patch n) (V : Field n) (M : Link 4 n → ℍ) :
    ∃p : Spins D, ∀u,angularCost D V M p≤angularCost D V M u := by
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_angularCost D V M).continuousOn
  exact ⟨p,fun u=>hp (mem_univ u)⟩

private def centerRow (V : Field n) (M : Link 4 n → ℍ) (l : Link 4 n)
    (X : Site 4 n → ℍ) (x : Site 4 n) : ℍ :=
  (if l.1=x then transportBack V M l (X (head l)) else 0)+
  (if head l=x then transport V M l (X l.1) else 0)

private def center (D : Patch n) (V : Field n) (M : Link 4 n → ℍ)
    (p : Spins D) (x : Site 4 n) : ℍ :=
  ∑l∈incidentRows D,centerRow V M l (spinPoint D p) x

private lemma spinPoint_update (D : Patch n) (p : Spins D) (x : D) (g : SU2)
    (y : Site 4 n) :
    spinPoint D (Function.update p x g) y =
      if y=(x : Site 4 n) then quaternion g else spinPoint D p y := by
  by_cases h : y=(x : Site 4 n)
  · subst y
    simp [spinPoint,x.property]
  · by_cases hy : y∈D
    · have hne : (⟨y,hy⟩:D)≠x := fun hh=>h (congrArg Subtype.val hh)
      simp [spinPoint,hy,Function.update_of_ne hne,h]
    · simp [spinPoint,hy,h]

private lemma rowValue_update (D : Patch n) (V : Field n) (M : Link 4 n → ℍ)
    (p : Spins D) (x : D) (g : SU2) (l : Link 4 n) :
    rowValue V M l (spinPoint D (Function.update p x g))-
      rowValue V M l (spinPoint D p) =
    ⟪quaternion g-spinPoint D p x,centerRow V M l (spinPoint D p) x⟫_ℝ := by
  unfold rowValue centerRow
  rw [spinPoint_update,spinPoint_update]
  by_cases ht : l.1=(x : Site 4 n)
  · have hh : head l≠(x : Site 4 n) := fun h=>tail_ne_head l (ht.trans h.symm)
    simp only [ht,hh,ite_true,ite_false,add_zero]
    rw [inner_transportBack,inner_transportBack,inner_sub_left]
  · by_cases hh : head l=(x : Site 4 n)
    · simp only [ht,hh,ite_true,ite_false,zero_add,inner_sub_left]
    · simp [ht,hh]

private lemma angularCost_sub_update (D : Patch n) (V : Field n) (M : Link 4 n → ℍ)
    (p : Spins D) (x : D) (g : SU2) :
    angularCost D V M p-angularCost D V M (Function.update p x g) =
    ⟪quaternion g-spinPoint D p x,center D V M p x⟫_ℝ := by
  unfold angularCost center
  rw [←sum_sub_distrib,inner_sum]
  apply sum_congr rfl
  intro l _
  linarith only [rowValue_update D V M p x g l]

private lemma center_aligned (D : Patch n) (V : Field n) (M : Link 4 n → ℍ)
    (p : Spins D) (hp : ∀u,angularCost D V M p≤angularCost D V M u) (x : D) :
    center D V M p x=‖center D V M p x‖ • spinPoint D p x := by
  let C := center D V M p x
  obtain ⟨g,hg⟩ := WilsonKernelGaugeOrbit.exists_pairing_norm C
  have h := sub_nonpos.mpr (hp (Function.update p x g))
  rw [angularCost_sub_update,inner_sub_left] at h
  change ⟪quaternion g,C⟫_ℝ-⟪spinPoint D p x,C⟫_ℝ≤0 at h
  change ⟪quaternion g,C⟫_ℝ=‖C‖ at hg
  have hC : ⟪spinPoint D p x,C⟫_ℝ=‖C‖ := by
    apply le_antisymm
    · simpa only [norm_spinPoint,one_mul] using real_inner_le_norm (spinPoint D p x) C
    · linarith only [hg,h]
  have hsq : ‖C-‖C‖ • spinPoint D p x‖^2=0 := by
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg C),
      norm_spinPoint,mul_one,inner_smul_right]
    have he : ⟪C,spinPoint D p x⟫_ℝ=‖C‖ := by
      rw [real_inner_comm, hC]
    rw [he]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa only [pow_eq_zero_iff (by decide : 2≠0)] using hsq))

private lemma sum_at {X : Type*} [DecidableEq X] {A : Type*} [AddCommMonoid A]
    (D : Finset X) (y : X) (F : X→A) (hF : ∀x∉D,F x=0) :
    (∑x∈D,if y=x then F x else 0)=F y := by
  by_cases hy : y∈D
  · rw [sum_eq_single_of_mem y hy]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
  · rw [hF y hy]
    exact sum_eq_zero (fun x hx=>by
      have hne : y≠x := fun h=>hy (h.symm ▸ hx)
      simp [hne])

private lemma sum_inner_centerRow (D : Patch n) (V : Field n) (M : Link 4 n → ℍ)
    (l : Link 4 n) (P e : Site 4 n → ℍ) (he : ∀x∉D,e x=0) :
    (∑x∈D,⟪e x,centerRow V M l P x⟫_ℝ)=
      ⟪e l.1,transportBack V M l (P (head l))⟫_ℝ+
      ⟪e (head l),transport V M l (P l.1)⟫_ℝ := by
  have h (x : Site 4 n) :
      ⟪e x,centerRow V M l P x⟫_ℝ =
        (if l.1=x then ⟪e x,transportBack V M l (P (head l))⟫_ℝ else 0)+
        (if head l=x then ⟪e x,transport V M l (P l.1)⟫_ℝ else 0) := by
    unfold centerRow
    rw [inner_add_right]
    split_ifs <;> simp
  simp_rw [h]
  rw [sum_add_distrib]
  rw [sum_at D l.1 (fun x=>⟪e x,transportBack V M l (P (head l))⟫_ℝ)
      (fun x hx=>by simp [he x hx]),
    sum_at D (head l) (fun x=>⟪e x,transport V M l (P l.1)⟫_ℝ)
      (fun x hx=>by simp [he x hx])]

private lemma rowValue_add (V : Field n) (M : Link 4 n → ℍ) (l : Link 4 n)
    (P e : Site 4 n→ℍ) :
    rowValue V M l (P+e)=rowValue V M l P+rowValue V M l e+
      (⟪e l.1,transportBack V M l (P (head l))⟫_ℝ+
        ⟪e (head l),transport V M l (P l.1)⟫_ℝ) := by
  simp only [rowValue,Pi.add_apply,transport_add,inner_add_left,inner_add_right]
  rw [inner_transportBack V M l (e l.1) (P (head l))]
  ring

private lemma centerRow_inner (V : Field n) (M : Link 4 n → ℍ) (l : Link 4 n)
    (P : Site 4 n → ℍ) (x : Site 4 n) :
    ⟪P x,centerRow V M l P x⟫_ℝ =
      (if l.1=x then rowValue V M l P else 0)+
      (if head l=x then rowValue V M l P else 0) := by
  unfold centerRow rowValue
  rw [inner_add_right]
  by_cases ht : l.1=x <;> by_cases hh : head l=x
  · exact (tail_ne_head l (ht.trans hh.symm)).elim
  · simp only [ht,hh,ite_true,ite_false,inner_zero_right,add_zero]
    rw [inner_transportBack]
  · simp [ht,hh]
  · simp [ht,hh]

private lemma inner_sub_unit (a b : ℍ) (ha : ‖a‖=1) (hb : ‖b‖=1) :
    ⟪a-b,b⟫_ℝ= -(‖a-b‖^2)/2 := by
  rw [inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real,ha,hb]
  ring

private lemma sum_center_mass (D : Patch n) (V : Field n) (M : Link 4 n → ℍ)
    (p : Spins D) (f : Site 4 n → ℝ) (hf : ∀x∉D,f x=0) :
    (∑x∈D,⟪spinPoint D p x,center D V M p x⟫_ℝ*f x) =
      ∑l∈incidentRows D,rowValue V M l (spinPoint D p)*(f l.1+f (head l)) := by
  simp only [center,inner_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  simp_rw [centerRow_inner,add_mul,ite_mul,zero_mul]
  rw [sum_add_distrib,
    sum_at D l.1 (fun x=>rowValue V M l (spinPoint D p)*f x)
      (fun x hx=>by simp [hf x hx]),
    sum_at D (head l) (fun x=>rowValue V M l (spinPoint D p)*f x)
      (fun x hx=>by simp [hf x hx]),mul_add]

/-- Tangential component of the local quaternion center at a trial field. -/
def tangentResidual (D : Patch n) (V : Field n) (M : Link 4 n → ℍ) (p : Spins D)
    (x : Site 4 n) : ℍ :=
  center D V M p x-⟪spinPoint D p x,center D V M p x⟫_ℝ • spinPoint D p x

private lemma tangentResidual_minimum (D : Patch n) (V : Field n) (M : Link 4 n → ℍ)
    (p : Spins D) (hp : ∀u,angularCost D V M p≤angularCost D V M u) (x : Site 4 n) (hx : x∈D) :
    tangentResidual D V M p x=0 := by
  have he := center_aligned D V M p hp (⟨x,hx⟩:D)
  change center D V M p x=‖center D V M p x‖ • spinPoint D p x at he
  unfold tangentResidual
  nth_rw 1 [he]
  have hinner : ⟪spinPoint D p x,center D V M p x⟫_ℝ=‖center D V M p x‖ := by
    nth_rw 1 [he]
    simp [inner_smul_right,norm_spinPoint]
  rw [hinner,sub_self]

private def angularQuadratic (D : Patch n) (V : Field n) (M : Link 4 n → ℍ)
    (p : Spins D) (e : Site 4 n → ℍ) : ℝ :=
  ∑l∈incidentRows D,
    (rowValue V M l (spinPoint D p)*(‖e l.1‖^2+‖e (head l)‖^2)/2-rowValue V M l e)

/-- Exact finite quadratic expansion with a tangential residual.
The radial part of the linear term is absorbed using the unit constraint. -/
private theorem angularCost_sub_trial (D : Patch n) (V : Field n) (M : Link 4 n → ℍ)
    (p u : Spins D) :
    let e := spinPoint D u-spinPoint D p
    angularCost D V M u-angularCost D V M p =
      angularQuadratic D V M p e-∑x∈D,⟪e x,tangentResidual D V M p x⟫_ℝ := by
  let P := spinPoint D p
  let e := spinPoint D u-spinPoint D p
  have he (x : Site 4 n) (hx : x∉D) : e x=0 := by simp [e,spinPoint,hx]
  have hu : spinPoint D u=P+e := by
    funext x
    simp [P,e]
  have hc (x : Site 4 n) :
      ⟪e x,center D V M p x⟫_ℝ=
        -(⟪P x,center D V M p x⟫_ℝ*‖e x‖^2)/2+⟪e x,tangentResidual D V M p x⟫_ℝ := by
    unfold tangentResidual
    rw [inner_sub_right,inner_smul_right]
    change _= -(⟪P x,center D V M p x⟫_ℝ*‖e x‖^2)/2+
      (⟪e x,center D V M p x⟫_ℝ-⟪P x,center D V M p x⟫_ℝ*⟪spinPoint D u x-P x,P x⟫_ℝ)
    rw [inner_sub_unit _ _ (norm_spinPoint D u x) (norm_spinPoint D p x)]
    dsimp only [e,P,Pi.sub_apply]
    ring
  have hlin :
      (∑l∈incidentRows D, (rowValue V M l (P+e)-rowValue V M l P-rowValue V M l e)) =
        ∑x∈D,⟪e x,center D V M p x⟫_ℝ := by
    simp only [center,inner_sum]
    rw [sum_comm (s:=D)]
    apply sum_congr rfl
    intro l _
    rw [sum_inner_centerRow D V M l P e he,rowValue_add]
    ring
  have hmass := sum_center_mass D V M p (fun x=>‖e x‖^2)
    (fun x hx=>by simp [he x hx])
  have hc' : (∑x∈D,⟪e x,center D V M p x⟫_ℝ)=
      -(∑x∈D,⟪P x,center D V M p x⟫_ℝ*‖e x‖^2)/2+
        (∑x∈D,⟪e x,tangentResidual D V M p x⟫_ℝ) := by
    rw [←sum_neg_distrib,sum_div,←sum_add_distrib]
    exact sum_congr rfl (fun x _=>hc x)
  rw [hc',hmass] at hlin
  change angularCost D V M u-angularCost D V M p =
    angularQuadratic D V M p e-∑x∈D,⟪e x,tangentResidual D V M p x⟫_ℝ
  unfold angularCost angularQuadratic
  rw [hu,←sum_sub_distrib]
  have hdiff :
      (∑l∈incidentRows D, (‖M l‖-rowValue V M l (P+e)-
        (‖M l‖-rowValue V M l P)))=
      - (∑l∈incidentRows D,(rowValue V M l (P+e)-rowValue V M l P)) := by
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro l _
    ring
  rw [hdiff,sum_sub_distrib,sum_sub_distrib,←sum_div]
  simp only [sum_sub_distrib] at hlin
  linarith only [hlin]

/-- Exact cost difference around the actual optimum, on all group fields. -/
theorem angularCost_sub_minimum (D : Patch n) (V : Field n) (M : Link 4 n → ℍ)
    (p u : Spins D) (hp : ∀g,angularCost D V M p≤angularCost D V M g) :
    let e := spinPoint D u-spinPoint D p
    angularCost D V M u-angularCost D V M p =
      ∑l∈incidentRows D,
        (rowValue V M l (spinPoint D p)*(‖e l.1‖^2+‖e (head l)‖^2)/2-rowValue V M l e) := by
  dsimp only
  rw [angularCost_sub_trial]
  have h :
      (∑x∈D,⟪(spinPoint D u-spinPoint D p) x,tangentResidual D V M p x⟫_ℝ)=0 :=
    sum_eq_zero (fun x hx=>by rw [tangentResidual_minimum D V M p hp x hx,inner_zero_right])
  rw [h,sub_zero,angularQuadratic]

private def endMass (l : Link 4 n) (e : Site 4 n → ℍ) : ℝ :=
  ‖e l.1‖^2+‖e (head l)‖^2

private def dirichletRow (V : Field n) (M : Link 4 n → ℍ) (l : Link 4 n)
    (e : Site 4 n → ℍ) : ℝ :=
  ‖M l‖*endMass l e/2-rowValue V M l e

private lemma dirichletRow_bounds (V : Field n) (M : Link 4 n → ℍ) (l : Link 4 n)
    (e : Site 4 n → ℍ) :
    0≤dirichletRow V M l e ∧ dirichletRow V M l e≤‖M l‖*endMass l e := by
  have hr := abs_real_inner_le_norm (e (head l)) (transport V M l (e l.1))
  rw [norm_transport] at hr
  have h₁ : ‖e (head l)‖*(‖e l.1‖*‖M l‖)≤‖M l‖*endMass l e/2 := by
    unfold endMass
    nlinarith only [mul_nonneg (norm_nonneg (M l))
      (sq_nonneg (‖e l.1‖-‖e (head l)‖))]
  have h₂ := abs_le.mp (hr.trans h₁)
  unfold dirichletRow rowValue
  constructor <;> linarith only [h₂.1,h₂.2]

private lemma dirichlet_pin_lower (D : Patch n) (V : Field n) (M : Link 4 n → ℍ)
    (μ : Fin 4) (hpin : ∀x∈D,head (x,μ)∉D)
    (hr : ∀x∈D,(1:ℝ)/2≤‖M (x,μ)‖)
    (e : Site 4 n → ℍ) (he : ∀x∉D,e x=0) :
    (1/4:ℝ)*(∑x∈D,‖e x‖^2)≤∑l∈incidentRows D,dirichletRow V M l e := by
  let I : Finset (Link 4 n) := D.image (fun x=>(x,μ))
  have hI : I⊆incidentRows D := by
    intro l hl
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hl
    exact (mem_incidentRows D _).mpr (Or.inl hx)
  have hII := sum_le_sum_of_subset_of_nonneg hI
    (fun l _ _ => (dirichletRow_bounds V M l e).1)
  change (∑l∈I,dirichletRow V M l e)≤_ at hII
  unfold I at hII
  rw [sum_image (fun x _ y _ h=>congrArg Prod.fst h)] at hII
  refine le_trans ?_ hII
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  simp only [dirichletRow,endMass,rowValue,he _ (hpin x hx),norm_zero,zero_pow (by decide : 2≠0),
    add_zero,inner_zero_left]
  nlinarith only [mul_le_mul_of_nonneg_right (hr x hx) (sq_nonneg ‖e x‖)]

private lemma sum_link_ends (f : Site 4 n→ℝ) :
    (∑l : Link 4 n, (f l.1+f (head l))) = 8*∑x : Site 4 n,f x := by
  rw [sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type]
  change (∑x : Site 4 n,∑_μ : Fin 4,f x)+(∑x : Site 4 n,∑μ : Fin 4,f (x+step μ))=_
  have hshift (μ : Fin 4) : (∑x : Site 4 n,f (x+step μ))=∑x : Site 4 n,f x :=
    Equiv.sum_comp (Equiv.addRight (step μ)) f
  rw [sum_comm (s:=(univ:Finset (Site 4 n))) (t:=(univ:Finset (Fin 4)))
    (f:=fun x μ=>f (x+step μ))]
  simp_rw [hshift]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←mul_sum]
  ring

private lemma dirichlet_upper (D : Patch n) (V : Field n) (M : Link 4 n → ℍ)
    (hM : ∀l,‖M l‖≤1) (e : Site 4 n → ℍ) (he : ∀x∉D,e x=0) :
    (∑l∈incidentRows D,dirichletRow V M l e)≤8*∑x∈D,‖e x‖^2 := by
  have hE (l : Link 4 n) : 0≤endMass l e := by
    unfold endMass
    positivity
  calc
    _ ≤ ∑l∈incidentRows D,endMass l e :=
      sum_le_sum (fun l _=>(dirichletRow_bounds V M l e).2.trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hM l) (hE l)))
    _ ≤ ∑l : Link 4 n,endMass l e :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _=>hE l)
    _ = _ := by
      change (∑l : Link 4 n, (‖e l.1‖^2+‖e (head l)‖^2))=_
      rw [sum_link_ends (fun x=>‖e x‖^2)]
      congr 1
      exact (sum_subset (subset_univ D) (fun x _ hx=>by simp [he x hx])).symm

private lemma endMass_le (D : Patch n) (l : Link 4 n) (e : Site 4 n→ℍ)
    (he : ∀x∉D,e x=0) : endMass l e≤∑x∈D,‖e x‖^2 := by
  unfold endMass
  by_cases ht : l.1∈D <;> by_cases hh : head l∈D
  · have hss : ({l.1,head l}:Finset _)⊆D := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with h|h
      · rwa [h]
      · rwa [h]
    have h := sum_le_sum_of_subset_of_nonneg hss (f:=fun x=>‖e x‖^2)
      (fun x _ _=>sq_nonneg ‖e x‖)
    simpa [sum_pair (tail_ne_head l)] using h
  · simpa [he _ hh] using
      (single_le_sum (f:=fun x=>‖e x‖^2) (fun x _=>sq_nonneg ‖e x‖) ht)
  · simpa [he _ ht] using
      (single_le_sum (f:=fun x=>‖e x‖^2) (fun x _=>sq_nonneg ‖e x‖) hh)
  · simp only [he _ ht,he _ hh,norm_zero,zero_pow (by decide : 2≠0),add_zero]
    exact sum_nonneg (fun x _=>sq_nonneg ‖e x‖)

def chordMass (D : Patch n) (p u : Spins D) : ℝ :=
  ∑x : D, ‖quaternion (u x)-quaternion (p x)‖^2

private lemma chordMass_eq (D : Patch n) (p u : Spins D) :
    chordMass D p u=∑x∈D,‖spinPoint D u x-spinPoint D p x‖^2 := by
  unfold chordMass
  rw [←Finset.sum_attach D (fun x=>‖spinPoint D u x-spinPoint D p x‖^2)]
  apply sum_congr rfl
  intro x _
  simp [spinPoint,x.property]

private theorem angularQuadratic_bounds (D : Patch n) (V : Field n) (M : Link 4 n → ℍ)
    (hM : ∀l,‖M l‖≤1)
    (μ : Fin 4) (hpin : ∀x∈D,head (x,μ)∉D)
    (hr : ∀x∈D,(1:ℝ)/2≤‖M (x,μ)‖)
    (p u : Spins D)
    (hsmall : angularCost D V M p≤1/4) :
    let e := spinPoint D u-spinPoint D p
    (1/8:ℝ)*chordMass D p u≤angularQuadratic D V M p e ∧
      angularQuadratic D V M p e≤8*chordMass D p u := by
  let e := spinPoint D u-spinPoint D p
  let c (l : Link 4 n) := ‖M l‖-rowValue V M l (spinPoint D p)
  let m := ∑x∈D,‖e x‖^2
  have hm : 0≤m := sum_nonneg (fun x _=>sq_nonneg ‖e x‖)
  have he (x : Site 4 n) (hx : x∉D) : e x=0 := by simp [e,spinPoint,hx]
  have hc (l : Link 4 n) : 0≤c l := sub_nonneg.mpr (rowValue_le D V M p l)
  have hM₀ : chordMass D p u=m := chordMass_eq D p u
  have hQ₁ := dirichlet_pin_lower D V M μ hpin hr e he
  have hQ₂ := dirichlet_upper D V M hM e he
  have hC₁ : 0≤∑l∈incidentRows D,c l*endMass l e :=
    sum_nonneg (fun l _=>mul_nonneg (hc l) (by unfold endMass; positivity))
  have hC₂ : (∑l∈incidentRows D,c l*endMass l e)≤(1/4:ℝ)*m := by
    calc
      _ ≤ ∑l∈incidentRows D,c l*m :=
        sum_le_sum (fun l _=>mul_le_mul_of_nonneg_left (endMass_le D l e he) (hc l))
      _ = angularCost D V M p*m := by unfold angularCost c; rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hm
  have hDiff : angularQuadratic D V M p e =
      (∑l∈incidentRows D,dirichletRow V M l e)-(∑l∈incidentRows D,c l*endMass l e)/2 := by
    rw [angularQuadratic,sum_div,←sum_sub_distrib]
    apply sum_congr rfl
    intro l _
    simp only [c,dirichletRow,endMass]
    change rowValue V M l (spinPoint D p)*(‖e l.1‖^2+‖e (head l)‖^2)/2-rowValue V M l e=_
    ring
  change (1/4:ℝ)*m≤_ at hQ₁
  change _≤8*m at hQ₂
  change (1/8:ℝ)*chordMass D p u≤angularQuadratic D V M p e ∧
    angularQuadratic D V M p e≤8*chordMass D p u
  rw [hM₀,hDiff]
  constructor <;> linarith only [hQ₁,hQ₂,hC₁,hC₂]

/-- A low minimum and one exterior pin per cell yield a volume-uniform
quadratic comparison above the actual angular minimum on the full group. -/
theorem angularCost_bounds (D : Patch n) (V : Field n) (M : Link 4 n → ℍ)
    (hM : ∀l,‖M l‖≤1)
    (μ : Fin 4) (hpin : ∀x∈D,head (x,μ)∉D)
    (hr : ∀x∈D,(1:ℝ)/2≤‖M (x,μ)‖)
    (p u : Spins D) (hp : ∀g,angularCost D V M p≤angularCost D V M g)
    (hsmall : angularCost D V M p≤1/4) :
    (1/8:ℝ)*chordMass D p u≤angularCost D V M u-angularCost D V M p ∧
      angularCost D V M u-angularCost D V M p≤8*chordMass D p u := by
  rw [angularCost_sub_minimum D V M p u hp]
  exact angularQuadratic_bounds D V M hM μ hpin hr p u hsmall

private lemma continuous_chordMass (D : Patch n) (p : Spins D) :
    Continuous (chordMass D p) := by
  unfold chordMass
  apply continuous_finsetSum
  intro x _
  fun_prop

private theorem integral_chordMass (D : Patch n) (p : Spins D) (c : ℝ) :
    (∫u : Spins D,Real.exp (-c*chordMass D p u))=(laplace (2*c))^D.card := by
  have h (u : Spins D) : Real.exp (-c*chordMass D p u) =
      ∏x : D,Real.exp (-((2*c)*SU2WilsonBlockIntegration.potential (u x*(p x)⁻¹))) := by
    unfold chordMass
    simp only [←WilsonActionTaylor.norm_relative_chord,norm_quaternion_sub_one_sq,mul_sum]
    rw [←Real.exp_sum]
    congr 1
    apply sum_congr rfl
    intro x _
    ring
  simp_rw [h]
  rw [MeasureTheory.volume_pi,integral_fintype_prod_eq_prod
    (μ:=fun _ : D=>(volume : Measure SU2))
    (fun x (g : SU2)=>Real.exp (-((2*c)*SU2WilsonBlockIntegration.potential (g*(p x)⁻¹))))]
  have hint (x : D) :
      (∫g : SU2,Real.exp (-(2*c)*SU2WilsonBlockIntegration.potential (g*(p x)⁻¹))) =
      laplace (2*c) := by
    unfold laplace
    simpa only [neg_mul] using integral_mul_right_eq_self
      (fun g : SU2=>Real.exp (-(2*c)*SU2WilsonBlockIntegration.potential g)) (p x)⁻¹
  calc
    _ = ∏ x ∈ D.attach,laplace (2*c) := by
      apply prod_congr rfl
      intro x _
      simpa only [neg_mul] using hint x
    _ = _ := by rw [prod_const,card_attach]

theorem angularMass_bounds (D : Patch n) (V : Field n) (M : Link 4 n → ℍ)
    (hM : ∀l,‖M l‖≤1)
    (μ : Fin 4) (hpin : ∀x∈D,head (x,μ)∉D)
    (hr : ∀x∈D,(1:ℝ)/2≤‖M (x,μ)‖)
    (p : Spins D) (hp : ∀g,angularCost D V M p≤angularCost D V M g)
    (hsmall : angularCost D V M p≤1/4) {s : ℝ} (hs : 0≤s) :
    let J := ∫g : Spins D,Real.exp (-s*(angularCost D V M g-angularCost D V M p))
    (laplace (16*s))^D.card≤J ∧ J≤(laplace (s/4))^D.card := by
  let L (g : Spins D) := Real.exp (-(8*s)*chordMass D p g)
  let J (g : Spins D) := Real.exp (-s*(angularCost D V M g-angularCost D V M p))
  let U (g : Spins D) := Real.exp (-(s/8)*chordMass D p g)
  have hL : Integrable L volume := CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by
    dsimp only [L]
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_chordMass D p)))
  have hJ : Integrable J volume := CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by
    dsimp only [J]
    exact Real.continuous_exp.comp
      (continuous_const.mul ((continuous_angularCost D V M).sub continuous_const)))
  have hU : Integrable U volume := CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by
    dsimp only [U]
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_chordMass D p)))
  have h₁ := integral_mono hL hJ (fun g=>Real.exp_le_exp.mpr (show
      -(8*s)*chordMass D p g≤-s*(angularCost D V M g-angularCost D V M p) from by
    nlinarith only [mul_le_mul_of_nonneg_left (angularCost_bounds D V M hM μ hpin hr p g hp hsmall).2 hs]))
  have h₂ := integral_mono hJ hU (fun g=>Real.exp_le_exp.mpr (show
      -s*(angularCost D V M g-angularCost D V M p)≤-(s/8)*chordMass D p g from by
    nlinarith only [mul_le_mul_of_nonneg_left (angularCost_bounds D V M hM μ hpin hr p g hp hsmall).1 hs]))
  change (∫g : Spins D,Real.exp (-(8*s)*chordMass D p g))≤_ at h₁
  change _≤(∫g : Spins D,Real.exp (-(s/8)*chordMass D p g)) at h₂
  rw [integral_chordMass,show 2*(8*s)=16*s by ring] at h₁
  rw [integral_chordMass,show 2*(s/8)=s/4 by ring] at h₂
  exact ⟨h₁,h₂⟩

/-- The exponential moment of the excess above the true patch minimum
uses the angular partition of the same connected graph as denominator. -/
theorem angularExcess_moment (D : Patch n) (V : Field n) (M : Link 4 n → ℍ)
    (hM : ∀l,‖M l‖≤1)
    (μ : Fin 4) (hpin : ∀x∈D,head (x,μ)∉D)
    (hr : ∀x∈D,(1:ℝ)/2≤‖M (x,μ)‖)
    (p : Spins D) (hp : ∀g,angularCost D V M p≤angularCost D V M g)
    (hsmall : angularCost D V M p≤1/4) {s : ℝ} (hs : 0<s) :
    let J (a : ℝ) := ∫g : Spins D,Real.exp (-a*(angularCost D V M g-angularCost D V M p))
    J (s/2)≤(128:ℝ)^(8*D.card)*J s := by
  let J (a : ℝ) := ∫g : Spins D,Real.exp (-a*(angularCost D V M g-angularCost D V M p))
  have h₁ := (angularMass_bounds D V M hM μ hpin hr p hp hsmall (s:=s/2) (by positivity)).2
  have h₂ := (angularMass_bounds D V M hM μ hpin hr p hp hsmall hs.le).1
  change J (s/2)≤(laplace (s/2/4))^D.card at h₁
  change (laplace (16*s))^D.card≤J s at h₂
  have hs₀ : 0<s/8 := by positivity
  have hL := laplace_le_ratio_pow_mul hs₀ (show s/8≤16*s by linarith)
  have hκ : (16*s)/(s/8)=128 := by field_simp; norm_num
  rw [hκ] at hL
  rw [show s/2/4=s/8 by ring] at h₁
  calc
    J (s/2)≤(laplace (s/8))^D.card := h₁
    _≤((128:ℝ)^8*laplace (16*s))^D.card :=
      pow_le_pow_left₀ (laplace_pos _).le hL _
    _=(128:ℝ)^(8*D.card)*(laplace (16*s))^D.card := by rw [mul_pow,pow_mul]
    _≤_ := mul_le_mul_of_nonneg_left h₂ (by positivity)

def minimumCost (D : Patch n) (V : Field n) (M : Link 4 n → ℍ) : ℝ :=
  sInf (Set.range (angularCost D V M))

private lemma minimumCost_eq (D : Patch n) (V : Field n) (M : Link 4 n → ℍ)
    (p : Spins D) (hp : ∀g,angularCost D V M p≤angularCost D V M g) :
    minimumCost D V M=angularCost D V M p := by
  unfold minimumCost
  apply le_antisymm
  · apply csInf_le _ (Set.mem_range_self p)
    use 0
    rintro _ ⟨g,rfl⟩
    exact angularCost_nonneg D V M g
  · exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨g,rfl⟩; exact hp g)

/-- A low-cost trial field with a small tangential residual gives a
global minimum enclosure. The residual is evaluated at the trial field
in the actual quaternion directions. -/
theorem minimumCost_trial_bounds (D : Patch n) (V : Field n) (M : Link 4 n → ℍ)
    (hM : ∀l,‖M l‖≤1) (μ : Fin 4) (hpin : ∀x∈D,head (x,μ)∉D)
    (hr : ∀x∈D,(1:ℝ)/2≤‖M (x,μ)‖) (p : Spins D) (hsmall : angularCost D V M p≤1/4) :
    angularCost D V M p-2*(∑x∈D,‖tangentResidual D V M p x‖^2)≤minimumCost D V M ∧
      minimumCost D V M≤angularCost D V M p := by
  obtain ⟨u,hu⟩ := exists_angularMinimum D V M
  let e := spinPoint D u-spinPoint D p
  let R := tangentResidual D V M p
  have he : chordMass D p u=∑x∈D,‖e x‖^2 := chordMass_eq D p u
  have hlin : (∑x∈D,⟪e x,R x⟫_ℝ)≤(1/8:ℝ)*chordMass D p u+2*(∑x∈D,‖R x‖^2) := by
    rw [he,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro x _
    exact (real_inner_le_norm (e x) (R x)).trans (by
      nlinarith only [sq_nonneg (‖e x‖-4*‖R x‖)])
  have hQ : (1/8:ℝ)*chordMass D p u≤angularQuadratic D V M p e :=
    (angularQuadratic_bounds D V M hM μ hpin hr p u hsmall).1
  have hcost : angularCost D V M u-angularCost D V M p=
      angularQuadratic D V M p e-∑x∈D,⟪e x,R x⟫_ℝ :=
    angularCost_sub_trial D V M p u
  rw [minimumCost_eq D V M u hu]
  exact ⟨by change angularCost D V M p-2*(∑x∈D,‖R x‖^2)≤_; linarith only [hcost,hlin,hQ],hu p⟩

private lemma continuous_angularCost_param (D : Patch n) (V : Field n) :
    Continuous (fun p : (Link 4 n→ℍ)×Spins D=>angularCost D V p.1 p.2) := by
  unfold angularCost
  apply continuous_finsetSum
  intro l _
  unfold rowValue transport
  fun_prop

lemma continuous_minimumCost (D : Patch n) (V : Field n) : Continuous (minimumCost D V) := by
  unfold minimumCost
  have h := isCompact_univ.continuous_sInf
    (f:=fun M (g : Spins D)=>angularCost D V M g) (continuous_angularCost_param D V)
  simpa only [Set.image_univ] using h

@[simp] private lemma extendSpin_one (D : Patch n) (x : Site 4 n) :
    extendSpin D 1 x=1 := by by_cases h : x∈D <;> simp [extendSpin,h]

private lemma extendSpin_mul (D : Patch n) (g u : Spins D) (x : Site 4 n) :
    extendSpin D (g*u) x=extendSpin D g x*extendSpin D u x := by
  by_cases h : x∈D <;> simp [extendSpin,h]

def patchGauge (D : Patch n) (u : Spins D) (x : Site 4 (doubleIndex n)) : SU2 :=
  extendSpin D u (WilsonMaxwellBlock.lowerSite x)

def rotateField (D : Patch n) (u : Spins D) (U : Field (doubleIndex n)) : Field (doubleIndex n) :=
  WilsonDyadicGeometry.gaugeAct (patchGauge D u) U

private lemma continuous_rotateField (D : Patch n) :
    Continuous (fun p : Spins D × Field (doubleIndex n)=>rotateField D p.1 p.2) := by
  apply continuous_pi
  intro l
  unfold rotateField patchGauge WilsonDyadicGeometry.gaugeAct
  fun_prop

private lemma mean_rotateField (D : Patch n) (u : Spins D) (U : Field (doubleIndex n)) (l : Link 4 n) :
    mean (rotateField D u U) l =
      frame (extendSpin D u l.1) (extendSpin D u (head l)) (mean U l) := by
  rw [rotateField,mean_gauge]
  simp only [patchGauge,WilsonMaxwellBlock.lowerSite_doubleSite,frame_apply,head]

private lemma rowValue_as_pairing (D : Patch n) (V : Field n) (M : Link 4 n→ℍ)
    (g : Spins D) (l : Link 4 n) :
    rowValue V M l (spinPoint D g)=pairing (V l)
      (frame (extendSpin D g l.1) (extendSpin D g (head l)) (M l)) :=
  (pairing_transport V M l _ _).symm

theorem angularCost_rotateField (D : Patch n) (V : Field n) (U : Field (doubleIndex n))
    (g u : Spins D) :
    angularCost D V (mean (rotateField D g U)) u=angularCost D V (mean U) (u*g) := by
  unfold angularCost
  apply sum_congr rfl
  intro l _
  rw [rowValue_as_pairing,rowValue_as_pairing,mean_rotateField,(frame _ _).norm_map,
    extendSpin_mul,extendSpin_mul]
  simp only [frame_apply,quaternion_mul,mul_inv_rev,mul_assoc]

theorem minimumCost_rotateField (D : Patch n) (V : Field n) (U : Field (doubleIndex n))
    (g : Spins D) :
    minimumCost D V (mean (rotateField D g U))=minimumCost D V (mean U) := by
  obtain ⟨p,hp⟩ := exists_angularMinimum D V (mean U)
  have he : (p*g⁻¹)*g=p := by group
  have hmin (v : Spins D) :
      angularCost D V (mean (rotateField D g U)) (p*g⁻¹)≤angularCost D V (mean (rotateField D g U)) v := by
    rw [angularCost_rotateField,angularCost_rotateField,he]
    exact hp _
  rw [minimumCost_eq D V _ (p*g⁻¹) hmin, minimumCost_eq D V _ p hp, angularCost_rotateField,he]

private lemma log_density_eq (s : ℝ) (V : Field n) (U : Field (doubleIndex n)) :
    Real.log (density n s (V,U))=∑l : Link 4 n,Real.log (rho s (mean U l) (V l)) := by
  change Real.log (∏l : Link 4 n,rho s (mean U l) (V l))=_
  exact Real.log_prod (fun l _=>(rho_pos s _ _).ne')

/-- The literal outgoing kernel changes only by the exact cost difference
on the incident rows. All untouched rows and all original normalizers
are retained in the common factor. -/
theorem density_rotateField (D : Patch n) (s : ℝ) (V : Field n) (U : Field (doubleIndex n))
    (g : Spins D) :
    density n s (V,rotateField D g U)=density n s (V,U)*
      Real.exp (-s*(angularCost D V (mean U) g-angularCost D V (mean U) 1)) := by
  let f (l : Link 4 n) := rowValue V (mean U) l (spinPoint D g)-
    rowValue V (mean U) l (spinPoint D 1)
  have hf (l : Link 4 n) (hl : l∉incidentRows D) : f l=0 := by
    have hn := not_or.mp (fun h=>hl ((mem_incidentRows D l).mpr h))
    simp only [f,rowValue,spinPoint,extendSpin_out D g hn.1,extendSpin_out D g hn.2,
      extendSpin_one,sub_self]
  have hcut : (∑l : Link 4 n,f l)=∑l∈incidentRows D,f l :=
    (sum_subset (subset_univ (incidentRows D)) (fun l _ hl=>hf l hl)).symm
  have hrow (l : Link 4 n) :
      Real.log (rho s (mean (rotateField D g U) l) (V l))-
        Real.log (rho s (mean U l) (V l))=s*f l := by
    rw [WilsonRegionalMinimum.log_rho_eq,WilsonRegionalMinimum.log_rho_eq,mean_rotateField,Z_frame]
    have h₁ : rowValue V (mean U) l (spinPoint D 1)=pairing (V l) (mean U l) := by
      rw [rowValue_as_pairing,extendSpin_one,extendSpin_one]
      simp
    unfold f
    rw [rowValue_as_pairing,h₁]
    ring
  have hd :
      Real.log (density n s (V,rotateField D g U))=
        Real.log (density n s (V,U))-s*(angularCost D V (mean U) g-angularCost D V (mean U) 1) := by
    apply sub_eq_iff_eq_add'.mp ?_
    rw [log_density_eq,log_density_eq,←sum_sub_distrib]
    simp only [hrow]
    rw [←mul_sum,hcut]
    unfold angularCost f
    simp only [sum_sub_distrib]
    ring
  have he := congrArg Real.exp hd
  simpa only [Real.exp_log (density_pos n s _),sub_eq_add_neg,Real.exp_add,neg_mul] using he

/-- The angular excess at the original field, over all allowed rotations
of this patch. This is a continuous function on the same current field. -/
def angularExcess (D : Patch n) (V : Field n) (U : Field (doubleIndex n)) : ℝ :=
  angularCost D V (mean U) 1-minimumCost D V (mean U)

lemma angularExcess_rotateField (D : Patch n) (V : Field n) (U : Field (doubleIndex n))
    (g : Spins D) :
    angularExcess D V (rotateField D g U)=angularCost D V (mean U) g-minimumCost D V (mean U) := by
  rw [angularExcess,angularCost_rotateField,one_mul,minimumCost_rotateField]

private lemma continuous_angularExcess (D : Patch n) (V : Field n) : Continuous (angularExcess D V) := by
  have hm : Continuous (fun U : Field (doubleIndex n)=>mean U) :=
    continuous_pi (fun l=>continuous_mean l)
  unfold angularExcess
  exact ((continuous_angularCost_param D V).comp (hm.prodMk continuous_const)).sub
    ((continuous_minimumCost D V).comp hm)

/-- The peak of the literal kernel on the patch orbit. This keeps the
actual row radii, their normalizers, the untouched rows, and the energy
at the true minimum. -/
def peakDensity (D : Patch n) (s : ℝ) (V : Field n) (U : Field (doubleIndex n)) : ℝ :=
  density n s (V,U)*Real.exp (s*angularExcess D V U)

lemma peakDensity_pos (D : Patch n) (s : ℝ) (V : Field n) (U : Field (doubleIndex n)) :
    0<peakDensity D s V U := mul_pos (density_pos n s _) (Real.exp_pos _)

private lemma continuous_peakDensity (D : Patch n) (s : ℝ) (V : Field n) :
    Continuous (peakDensity D s V) :=
  ((density n s).continuous.comp (continuous_const.prodMk continuous_id)).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_angularExcess D V)))

theorem density_rotateField_eq_peak (D : Patch n) (s : ℝ) (V : Field n)
    (U : Field (doubleIndex n)) (g : Spins D) :
    density n s (V,rotateField D g U)=
      peakDensity D s V U*Real.exp (-s*(angularCost D V (mean U) g-minimumCost D V (mean U))) := by
  rw [density_rotateField,peakDensity,angularExcess,mul_assoc,←Real.exp_add]
  congr 2
  ring

theorem density_rotation_bounds (D : Patch n) {s : ℝ} (hs : 0≤s)
    (V : Field n) (U : Field (doubleIndex n))
    (μ : Fin 4) (hpin : ∀x∈D,head (x,μ)∉D)
    (hr : ∀x∈D,(1:ℝ)/2≤‖mean U (x,μ)‖)
    (hm : minimumCost D V (mean U)≤1/4) :
    let I := ∫g : Spins D,density n s (V,rotateField D g U)
    (laplace (16*s))^D.card*peakDensity D s V U≤I ∧
      I≤(laplace (s/4))^D.card*peakDensity D s V U := by
  obtain ⟨p,hp⟩ := exists_angularMinimum D V (mean U)
  rw [minimumCost_eq D V _ p hp] at hm
  have h := angularMass_bounds D V (mean U) (norm_mean_le U) μ hpin hr p hp hm hs
  dsimp only
  simp_rw [density_rotateField_eq_peak,minimumCost_eq D V _ p hp,integral_const_mul]
  constructor
  · rw [mul_comm ((laplace (16*s))^D.card)]
    exact mul_le_mul_of_nonneg_left h.1 (peakDensity_pos D s V U).le
  · rw [mul_comm ((laplace (s/4))^D.card)]
    exact mul_le_mul_of_nonneg_left h.2 (peakDensity_pos D s V U).le

/-- Both sides use the actual kernel, including the radii and their
normalizers. The only tilt is by the excess over the true patch minimum. -/
theorem density_rotation_moment (D : Patch n) {s : ℝ} (hs : 0<s)
    (V : Field n) (U : Field (doubleIndex n))
    (μ : Fin 4) (hpin : ∀x∈D,head (x,μ)∉D)
    (hr : ∀x∈D,(1:ℝ)/2≤‖mean U (x,μ)‖)
    (hm : minimumCost D V (mean U)≤1/4) :
    (∫g : Spins D,density n s (V,rotateField D g U)*
      Real.exp ((s/2)*angularExcess D V (rotateField D g U))) ≤
      (128:ℝ)^(8*D.card)*(∫g : Spins D,density n s (V,rotateField D g U)) := by
  obtain ⟨p,hp⟩ := exists_angularMinimum D V (mean U)
  rw [minimumCost_eq D V _ p hp] at hm
  let E := angularCost D V (mean U)
  let A := peakDensity D s V U
  have hA : 0≤A := (peakDensity_pos D s V U).le
  have hR (g : Spins D) : density n s (V,rotateField D g U)=A*Real.exp (-s*(E g-E p)) := by
    rw [density_rotateField_eq_peak,minimumCost_eq D V _ p hp]
  have hL (g : Spins D) : density n s (V,rotateField D g U)*
      Real.exp ((s/2)*angularExcess D V (rotateField D g U)) =
      A*Real.exp (-(s/2)*(E g-E p)) := by
    rw [hR,angularExcess_rotateField,minimumCost_eq D V _ p hp,mul_assoc,←Real.exp_add]
    congr 2
    unfold E
    ring
  simp_rw [hL,hR,integral_const_mul]
  rw [mul_left_comm ((128:ℝ)^(8*D.card)) A]
  exact mul_le_mul_of_nonneg_left
    (angularExcess_moment D V (mean U) (norm_mean_le U) μ hpin hr p hp hm hs) hA

private lemma integrable_rotation (D : Patch n) (F : C(Field (doubleIndex n),ℝ)) :
    Integrable (fun p : Field (doubleIndex n) × Spins D=>F (rotateField D p.2 p.1))
      ((volume : Measure (Field (doubleIndex n))).prod (volume : Measure (Spins D))) := by
  have hswap : Continuous (Prod.swap : Field (doubleIndex n) × Spins D →
      Spins D × Field (doubleIndex n)) := continuous_swap
  have hrotate := (continuous_rotateField D).comp hswap
  have hc : Continuous (fun p : Field (doubleIndex n) × Spins D=>F (rotateField D p.2 p.1)) :=
    F.continuous.comp hrotate
  exact CompactTransferGap.IntegralKernel.integrable_continuous_fun _ hc

private lemma integral_rotation_eq (D : Patch n) (F : C(Field (doubleIndex n),ℝ)) :
    (∫U : Field (doubleIndex n),∫g : Spins D,F (rotateField D g U)) =
      ∫U : Field (doubleIndex n),F U := by
  rw [integral_integral_swap (integrable_rotation D F)]
  have h (g : Spins D) :
      (∫U : Field (doubleIndex n),F (rotateField D g U))=∫U : Field (doubleIndex n),F U := by
    have hm := SU2WilsonAveragedGauge.measurePreserving_gaugeAct (patchGauge D g)
    have hi := integral_map_of_stronglyMeasurable (μ:=(volume : Measure (Field (doubleIndex n))))
      hm.measurable F.continuous.stronglyMeasurable
    rw [hm.map_eq] at hi
    exact hi.symm
  simp_rw [h]
  simp

/-- A nonnegative invariant incoming weight, with its actual multiplier
on this angular region, uses the very same marked weight as denominator. -/
theorem markedAngularMoment_le (D : Patch n) {s : ℝ} (hs : 0<s)
    (V : Field n) (μ : Fin 4) (hpin : ∀x∈D,head (x,μ)∉D)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0≤W U)
    (hInv : ∀g U,W (rotateField D g U)=W U)
    (hgood : ∀U,0<W U→minimumCost D V (mean U)≤1/4 ∧
      ∀x∈D,(1:ℝ)/2≤‖mean U (x,μ)‖) :
    (∫U : Field (doubleIndex n),W U*density n s (V,U)*
      Real.exp ((s/2)*angularExcess D V U)) ≤
      (128:ℝ)^(8*D.card)*(∫U : Field (doubleIndex n),W U*density n s (V,U)) := by
  let I : C(Field (doubleIndex n),ℝ) :=
    ⟨fun U=>W U*density n s (V,U),
      W.continuous.mul ((density n s).continuous.comp (continuous_const.prodMk continuous_id))⟩
  let J : C(Field (doubleIndex n),ℝ) :=
    ⟨fun U=>I U*Real.exp ((s/2)*angularExcess D V U),
      I.continuous.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_angularExcess D V)))⟩
  change (∫U,J U)≤(128:ℝ)^(8*D.card)*(∫U,I U)
  rw [←integral_rotation_eq D J,←integral_rotation_eq D I,←integral_const_mul]
  apply integral_mono (integrable_rotation D J).integral_prod_left
    ((integrable_rotation D I).integral_prod_left.const_mul _)
  intro U
  simp only [I,J,ContinuousMap.coe_mk,hInv]
  by_cases hz : W U=0
  · simp [hz]
  · obtain ⟨hm,hr⟩ := hgood U (lt_of_le_of_ne (hW U) (Ne.symm hz))
    simp_rw [mul_assoc,integral_const_mul]
    simpa only [mul_left_comm ((128:ℝ)^(8*D.card)) (W U)] using
      mul_le_mul_of_nonneg_left (density_rotation_moment D hs V U μ hpin hr hm) (hW U)

def peakPartition (D : Patch n) (s : ℝ) (V : Field n) (W : C(Field (doubleIndex n),ℝ)) : ℝ :=
  ∫U,W U*peakDensity D s V U

/-- The mass at the actual maximizing rotations is a common reference
for any invariant mark. These bounds retain its physical minimum. -/
theorem markedPartition_bounds (D : Patch n) {s : ℝ} (hs : 0≤s)
    (V : Field n) (μ : Fin 4) (hpin : ∀x∈D,head (x,μ)∉D)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0≤W U)
    (hInv : ∀g U,W (rotateField D g U)=W U)
    (hgood : ∀U,0<W U→minimumCost D V (mean U)≤1/4 ∧
      ∀x∈D,(1:ℝ)/2≤‖mean U (x,μ)‖) :
    (laplace (16*s))^D.card*peakPartition D s V W≤coarseDensity n s W V ∧
      coarseDensity n s W V≤(laplace (s/4))^D.card*peakPartition D s V W := by
  let I : C(Field (doubleIndex n),ℝ) :=
    ⟨fun U=>W U*density n s (V,U),
      W.continuous.mul ((density n s).continuous.comp (continuous_const.prodMk continuous_id))⟩
  let P : C(Field (doubleIndex n),ℝ) :=
    ⟨fun U=>W U*peakDensity D s V U,W.continuous.mul (continuous_peakDensity D s V)⟩
  let L := (laplace (16*s))^D.card
  let H := (laplace (s/4))^D.card
  change L*(∫U,P U)≤(∫U,I U) ∧ (∫U,I U)≤H*(∫U,P U)
  rw [←integral_rotation_eq D I,←integral_const_mul,←integral_const_mul]
  have hI := (integrable_rotation D I).integral_prod_left
  have hP := CompactTransferGap.IntegralKernel.integrable_continuous_fun
    (volume : Measure (Field (doubleIndex n))) P.continuous
  have hb (U : Field (doubleIndex n)) :
      L*P U≤(∫g : Spins D,I (rotateField D g U)) ∧
        (∫g : Spins D,I (rotateField D g U))≤H*P U := by
    simp only [I,P,ContinuousMap.coe_mk,hInv,integral_const_mul]
    by_cases hz : W U=0
    · simp [hz]
    · obtain ⟨hm,hr⟩ := hgood U (lt_of_le_of_ne (hW U) (Ne.symm hz))
      have h := density_rotation_bounds D hs V U μ hpin hr hm
      exact ⟨by rw [mul_left_comm L]; exact mul_le_mul_of_nonneg_left h.1 (hW U),
        by rw [mul_left_comm H]; exact mul_le_mul_of_nonneg_left h.2 (hW U)⟩
  exact ⟨integral_mono (hP.const_mul L) hI (fun U=>(hb U).1),
    integral_mono hI (hP.const_mul H) (fun U=>(hb U).2)⟩

private lemma peakPartition_nonneg (D : Patch n) (s : ℝ) (V : Field n)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0≤W U) :
    0≤peakPartition D s V W :=
  integral_nonneg (fun U=>mul_nonneg (hW U) (peakDensity_pos D s V U).le)

private lemma peakPartition_pos (D : Patch n) (s : ℝ) (V : Field n)
    (W : C(Field (doubleIndex n),ℝ)) (hW : ∀U,0≤W U) (U : Field (doubleIndex n)) (hU : 0<W U) :
    0<peakPartition D s V W := by
  have hc : Continuous (fun X=>W X*peakDensity D s V X) :=
    W.continuous.mul (continuous_peakDensity D s V)
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
    (fun X=>mul_nonneg (hW X) (peakDensity_pos D s V X).le)
    (mul_pos hU (peakDensity_pos D s V U)).ne'

/-- Comparing two marks costs at most one ratio of the patch Haar
factors. All weight differences remain in the two true-peak partitions. -/
theorem markedPartition_ratio_le (D : Patch n) {s : ℝ} (hs : 0<s)
    (V : Field n) (μ : Fin 4) (hpin : ∀x∈D,head (x,μ)∉D)
    (W₀ W₁ : C(Field (doubleIndex n),ℝ))
    (hW₀ : ∀U,0≤W₀ U) (hW₁ : ∀U,0≤W₁ U)
    (hInv₀ : ∀g U,W₀ (rotateField D g U)=W₀ U)
    (hInv₁ : ∀g U,W₁ (rotateField D g U)=W₁ U)
    (hgood₀ : ∀U,0<W₀ U→minimumCost D V (mean U)≤1/4 ∧
      ∀x∈D,(1:ℝ)/2≤‖mean U (x,μ)‖)
    (hgood₁ : ∀U,0<W₁ U→minimumCost D V (mean U)≤1/4 ∧
      ∀x∈D,(1:ℝ)/2≤‖mean U (x,μ)‖)
    (hpos : 0<peakPartition D s V W₀) :
    coarseDensity n s W₁ V/coarseDensity n s W₀ V≤
      (64:ℝ)^(8*D.card)*(peakPartition D s V W₁/peakPartition D s V W₀) := by
  let L := (laplace (16*s))^D.card
  let H := (laplace (s/4))^D.card
  have hL : 0<L := pow_pos (laplace_pos _) _
  have hH := laplace_le_ratio_pow_mul (show 0<s/4 by positivity) (show s/4≤16*s by linarith)
  have hratio : (16*s)/(s/4)=64 := by field_simp; norm_num
  rw [hratio] at hH
  have hPow : H≤(64:ℝ)^(8*D.card)*L := by
    dsimp only [H,L]
    rw [pow_mul,←mul_pow]
    exact pow_le_pow_left₀ (laplace_pos _).le hH _
  have h₀ : L*peakPartition D s V W₀≤coarseDensity n s W₀ V :=
    (markedPartition_bounds D hs.le V μ hpin W₀ hW₀ hInv₀ hgood₀).1
  have h₁ : coarseDensity n s W₁ V≤H*peakPartition D s V W₁ :=
    (markedPartition_bounds D hs.le V μ hpin W₁ hW₁ hInv₁ hgood₁).2
  have hP₁ := peakPartition_nonneg D s V W₁ hW₁
  calc
    _ ≤ (H*peakPartition D s V W₁)/(L*peakPartition D s V W₀) :=
      div_le_div₀ (mul_nonneg (pow_pos (laplace_pos _) _).le hP₁) h₁ (mul_pos hL hpos) h₀
    _ = (H/L)*(peakPartition D s V W₁/peakPartition D s V W₀) := mul_div_mul_comm _ _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hL).mpr hPow) (div_nonneg hP₁ hpos.le)

open WilsonKernelGaugeOrbit (windingInsertion windingInsertion_gauge wilsonPrefix_gauge)
open WilsonRegionalMinimum (wilsonPrefix wilsonPrefix_pos)

def windingPatchWeight (n h j : ℕ) (β₀ β t : ℝ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (B : C(Field (doubleIndex n),ℝ)) : C(Field (doubleIndex n),ℝ) :=
  coarseDensity (doubleIndex n) (4*β₀) (wilsonPrefix n h β₀)*windingInsertion j β t T*B

private lemma windingPatchWeight_nonneg (h j : ℕ) (β₀ β t : ℝ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : C(Field (doubleIndex n),ℝ))
    (hB : ∀U,0≤B U) (U : Field (doubleIndex n)) :
    0≤windingPatchWeight n h j β₀ β t T B U :=
  mul_nonneg (mul_nonneg (coarseDensity_pos _ _ _ (wilsonPrefix_pos n h β₀) U).le
    (Real.exp_pos _).le) (hB U)

private lemma windingPatchWeight_pos_iff (h j : ℕ) (β₀ β t : ℝ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : C(Field (doubleIndex n),ℝ))
    (U : Field (doubleIndex n)) :
    0<windingPatchWeight n h j β₀ β t T B U ↔ 0<B U :=
  mul_pos_iff_of_pos_left (mul_pos (coarseDensity_pos _ _ _ (wilsonPrefix_pos n h β₀) U)
    (Real.exp_pos _))

private lemma windingPatchWeight_invariant (D : Patch n) (h j : ℕ) (β₀ β t : ℝ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : C(Field (doubleIndex n),ℝ))
    (hInv : ∀g U,B (rotateField D g U)=B U) (g : Spins D) (U : Field (doubleIndex n)) :
    windingPatchWeight n h j β₀ β t T B (rotateField D g U)=windingPatchWeight n h j β₀ β t T B U := by
  simp only [windingPatchWeight,ContinuousMap.mul_apply]
  rw [hInv]
  simp only [rotateField,windingInsertion_gauge,
    SU2WilsonAveragedGauge.coarseDensity_gauge _ _ _ (wilsonPrefix_gauge n h β₀)]

/-- The incoming density is the actual Wilson prefix followed by its
actual marginal. The full integer-path source multiplies both integrals
with its original coupling, independently of the kernel calibration. -/
theorem wilson_windingAngularMoment_le (D : Patch n) (h j : ℕ) {β₀ : ℝ} (hβ₀ : 0<β₀)
    (β t : ℝ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (V : Field n) (μ : Fin 4) (hpin : ∀x∈D,head (x,μ)∉D)
    (B : C(Field (doubleIndex n),ℝ)) (hB : ∀U,0≤B U)
    (hInv : ∀g U,B (rotateField D g U)=B U)
    (hgood : ∀U,0<B U→minimumCost D V (mean U)≤1/4 ∧
      ∀x∈D,(1:ℝ)/2≤‖mean U (x,μ)‖) :
    let s := 4*β₀
    let W := windingPatchWeight n h j β₀ β t T B
    (∫U : Field (doubleIndex n),W U*density n s (V,U)*
      Real.exp ((s/2)*angularExcess D V U)) ≤
      (128:ℝ)^(8*D.card)*(∫U : Field (doubleIndex n),W U*density n s (V,U)) := by
  let s := 4*β₀
  exact markedAngularMoment_le D (show 0<s by positivity) V μ hpin _
    (windingPatchWeight_nonneg h j β₀ β t T B hB)
    (windingPatchWeight_invariant D h j β₀ β t T B hInv)
    (fun U hU=>hgood U ((windingPatchWeight_pos_iff h j β₀ β t T B U).mp hU))

/-- The same local cutoff and all of the actual Wilson prefix appear in
the sourced and unsourced partitions. The integer and winding energy
remains in the peak ratio. -/
theorem wilson_windingPartition_ratio_le (D : Patch n) (h j : ℕ) {β₀ : ℝ} (hβ₀ : 0<β₀)
    (β t : ℝ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (V : Field n) (μ : Fin 4) (hpin : ∀x∈D,head (x,μ)∉D)
    (B : C(Field (doubleIndex n),ℝ)) (hB : ∀U,0≤B U) (hpos : ∃U,0<B U)
    (hInv : ∀g U,B (rotateField D g U)=B U)
    (hgood : ∀U,0<B U→minimumCost D V (mean U)≤1/4 ∧
      ∀x∈D,(1:ℝ)/2≤‖mean U (x,μ)‖) :
    let s := 4*β₀
    let W₀ := windingPatchWeight n h j β₀ β 0 T B
    let W₁ := windingPatchWeight n h j β₀ β t T B
    0<coarseDensity n s W₀ V ∧
      coarseDensity n s W₁ V/coarseDensity n s W₀ V≤
        (64:ℝ)^(8*D.card)*(peakPartition D s V W₁/peakPartition D s V W₀) := by
  obtain ⟨U,hU⟩ := hpos
  let s := 4*β₀
  let W₀ := windingPatchWeight n h j β₀ β 0 T B
  let W₁ := windingPatchWeight n h j β₀ β t T B
  have hs : 0<s := by positivity
  have hw₀ := windingPatchWeight_nonneg h j β₀ β 0 T B hB
  have hw₁ := windingPatchWeight_nonneg h j β₀ β t T B hB
  have hi₀ := windingPatchWeight_invariant D h j β₀ β 0 T B hInv
  have hi₁ := windingPatchWeight_invariant D h j β₀ β t T B hInv
  have hg₀ (X) (hX : 0<W₀ X) := hgood X ((windingPatchWeight_pos_iff h j β₀ β 0 T B X).mp hX)
  have hg₁ (X) (hX : 0<W₁ X) := hgood X ((windingPatchWeight_pos_iff h j β₀ β t T B X).mp hX)
  have hp := peakPartition_pos D s V W₀ hw₀ U ((windingPatchWeight_pos_iff h j β₀ β 0 T B U).mpr hU)
  exact ⟨(mul_pos (pow_pos (laplace_pos _) _) hp).trans_le
      (markedPartition_bounds D hs.le V μ hpin W₀ hw₀ hi₀ hg₀).1,
    markedPartition_ratio_le D hs V μ hpin W₀ W₁ hw₀ hw₁ hi₀ hi₁ hg₀ hg₁ hp⟩

/-- An explicit invariant nonnegative weight for the angular region. It
is positive at the lift of every retained field, including curved ones. -/
def angularCutoff (D : Patch n) (V : Field n) (μ : Fin 4) : C(Field (doubleIndex n),ℝ) :=
  ⟨fun U=>max 0 (1-4*minimumCost D V (mean U))*
      ∏x : D,max 0 (2*‖mean U (x,μ)‖-1), by
    apply Continuous.mul
    · have hm : Continuous (fun U : Field (doubleIndex n)=>mean U) :=
        continuous_pi (fun l=>continuous_mean l)
      have hc := ((continuous_minimumCost D V).comp hm).const_mul (4:ℝ)
      have h := (continuous_const (y := (0:ℝ))).max ((continuous_const (y := (1:ℝ))).sub hc)
      exact h
    · apply continuous_finsetProd
      intro x _
      have hm : Continuous (fun U : Field (doubleIndex n)=>mean U ((x:Site 4 n),μ)) :=
        continuous_mean ((x:Site 4 n),μ)
      exact continuous_const.max ((continuous_const.mul hm.norm).sub continuous_const)⟩

lemma angularCutoff_nonneg (D : Patch n) (V : Field n) (μ : Fin 4) (U : Field (doubleIndex n)) :
    0≤angularCutoff D V μ U := mul_nonneg (le_max_left _ _) (prod_nonneg (fun _ _=>le_max_left _ _))

lemma angularCutoff_invariant (D : Patch n) (V : Field n) (μ : Fin 4)
    (g : Spins D) (U : Field (doubleIndex n)) :
    angularCutoff D V μ (rotateField D g U)=angularCutoff D V μ U := by
  have h (x : D) : ‖mean (rotateField D g U) ((x:Site 4 n),μ)‖=‖mean U ((x:Site 4 n),μ)‖ := by
    rw [mean_rotateField,(frame _ _).norm_map]
  simp only [angularCutoff,ContinuousMap.coe_mk,minimumCost_rotateField,h]

lemma angularCutoff_admissible (D : Patch n) (V : Field n) (μ : Fin 4) (U : Field (doubleIndex n))
    (h : 0<angularCutoff D V μ U) :
    minimumCost D V (mean U)≤1/4 ∧ ∀x∈D,(1:ℝ)/2≤‖mean U (x,μ)‖ := by
  change 0<max 0 (1-4*minimumCost D V (mean U))*∏x : D,max 0 (2*‖mean U (x,μ)‖-1) at h
  constructor
  · by_contra! hs
    rw [max_eq_left (show 1-4*minimumCost D V (mean U)≤0 by linarith),zero_mul] at h
    exact (lt_irrefl _) h
  · intro x hx
    by_contra! hs
    have hz : max 0 (2*‖mean U (x,μ)‖-1)=0 := max_eq_left (by linarith)
    have hp : (∏y : D,max 0 (2*‖mean U (y,μ)‖-1))=0 :=
      prod_eq_zero (mem_univ (⟨x,hx⟩:D)) hz
    rw [hp,mul_zero] at h
    exact (lt_irrefl _) h

lemma minimumCost_referenceLift (D : Patch n) (V : Field n) :
    minimumCost D V (mean (WilsonBlockGauge.referenceLift V))=0 := by
  have hzero : angularCost D V (mean (WilsonBlockGauge.referenceLift V)) 1=0 := by
    unfold angularCost
    apply sum_eq_zero
    intro l _
    rw [rowValue_as_pairing,extendSpin_one,extendSpin_one,SU2WilsonAveragedRooted.mean_referenceLift,
      norm_quaternion]
    simp [frame_apply,SU2WilsonAveragedClassical.pairing_quaternion,
      SU2WilsonAssembly.Periodic.potential_one]
  rw [minimumCost_eq D V _ 1, hzero]
  intro g
  rw [hzero]
  exact angularCost_nonneg D V _ g

theorem angularCutoff_referenceLift (D : Patch n) (V : Field n) (μ : Fin 4) :
    angularCutoff D V μ (WilsonBlockGauge.referenceLift V)=1 := by
  norm_num [angularCutoff,minimumCost_referenceLift,SU2WilsonAveragedRooted.mean_referenceLift,norm_quaternion]

/-- All sites in a transverse slice have distinct transverse pins
pointing outside the patch. -/
theorem transverse_pins (D : Patch n) (μ : Fin 4) (a : ZMod (n+3)) (h : ∀x∈D,x μ=a) :
    ∀x∈D,head (x,μ)∉D := by
  intro x hx ht
  have hhead : (head (x,μ)) μ=a := h _ ht
  have hzero : (1 : ZMod (n+3))=0 := by
    apply add_left_cancel (a:=a)
    simpa only [head,Pi.add_apply,step,ite_true,h x hx,add_zero] using hhead
  let _ : Fact (1<n+3) := ⟨by omega⟩
  exact one_ne_zero hzero

/-- A patch with interior edges and a complete plaquette of retained
rows. The third direction gives the needed transverse pins. -/
def plaquettePatch (x : Site 4 n) : Patch n :=
  {x,x+step 0,x+step 1,x+step 0+step 1}

lemma plaquettePatch_pins (x : Site 4 n) :
    ∀y∈plaquettePatch x,head (y,2)∉plaquettePatch x := by
  apply transverse_pins _ 2 (x 2)
  intro y hy
  simp only [plaquettePatch,Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with rfl|rfl|rfl|rfl <;> simp [step,Pi.add_apply]

lemma plaquettePatch_card_le (x : Site 4 n) : (plaquettePatch x).card≤4 := by
  have h₁ := Finset.card_insert_le x ({x+step 0,x+step 1,x+step 0+step 1}:Patch n)
  have h₂ := Finset.card_insert_le (x+step 0) ({x+step 1,x+step 0+step 1}:Patch n)
  have h₃ := Finset.card_insert_le (x+step 1) ({x+step 0+step 1}:Patch n)
  rw [Finset.card_singleton] at h₃
  unfold plaquettePatch
  omega

/-- For an actual four-site plaquette patch the cutoff is supplied
explicitly. Its marked partition is positive for every retained field. -/
theorem wilson_plaquetteWindingRatio_le (x : Site 4 n) (h j : ℕ) {β₀ : ℝ} (hβ₀ : 0<β₀)
    (β t : ℝ) (T : Finset (Plaquette 4 (doubleIndex n))) (V : Field n) :
    let D := plaquettePatch x
    let s := 4*β₀
    let B := angularCutoff D V 2
    let W₀ := windingPatchWeight n h j β₀ β 0 T B
    let W₁ := windingPatchWeight n h j β₀ β t T B
    0<coarseDensity n s W₀ V ∧
      coarseDensity n s W₁ V/coarseDensity n s W₀ V≤
        (64:ℝ)^32*(peakPartition D s V W₁/peakPartition D s V W₀) := by
  let D := plaquettePatch x
  let s := 4*β₀
  let B := angularCutoff D V 2
  have hB := angularCutoff_nonneg D V 2
  have hw₀ := windingPatchWeight_nonneg h j β₀ β 0 T B hB
  have hw₁ := windingPatchWeight_nonneg h j β₀ β t T B hB
  have hratio := wilson_windingPartition_ratio_le D h j hβ₀ β t T V 2 (plaquettePatch_pins x)
    (angularCutoff D V 2) (angularCutoff_nonneg D V 2)
    ⟨WilsonBlockGauge.referenceLift V,by rw [angularCutoff_referenceLift]; norm_num⟩
    (angularCutoff_invariant D V 2) (angularCutoff_admissible D V 2)
  refine ⟨hratio.1,hratio.2.trans (mul_le_mul_of_nonneg_right ?_ (div_nonneg
    (peakPartition_nonneg D s V _ hw₁) (peakPartition_nonneg D s V _ hw₀)))⟩
  exact pow_le_pow_right₀ (by norm_num) (by have hh := plaquettePatch_card_le x; change #D≤4 at hh; omega)

end Mettapedia.QuantumTheory.YangMills.WilsonKernelPatchRotation
