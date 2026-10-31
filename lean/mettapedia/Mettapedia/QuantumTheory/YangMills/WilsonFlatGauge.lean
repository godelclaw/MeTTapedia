/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedSeams
import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# Based gauge normal form of flat torus connections

On the existing periodic lattice, flat plaquettes make the lifted site-fibre
link shifts commute. Their integer action constructs a based gauge frame.
Every flat field is gauge equivalent to a seam field carrying commuting
fundamental holonomies. Each holonomy is the actual ordered product of
links around its coordinate circle, and the frame is one at the origin.
The converse seam flatness is proved for any commuting holonomy family.

The construction works for every group and every dimension on these tori.
It retains nontrivial global holonomies explicitly. It is an algebraic
normal form; no regularity of a background-dependent frame is asserted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Finset
open scoped Classical
namespace Mettapedia.QuantumTheory.YangMills.WilsonFlatGauge
open StrongCouplingCrossing WilsonDyadicGeometry
variable {d n : ℕ} {E : Type*} [Group E]

/-- Flat plaquettes give the exact adjacent-link exchange in either orientation. -/
lemma plaquette_exchange (U : Link d n → E)
    (hU : ∀p : Plaquette d n,holonomy (fun i => U (linkAt p i))=1)
    (x : Site d n) (μ ν : Fin d) :
    U (x,μ)*U (x+step μ,ν)=U (x,ν)*U (x+step ν,μ) := by
  rcases lt_trichotomy μ ν with h|h|h
  · have hp := hU (x,⟨(μ,ν),h⟩)
    change U (x,μ)*U (x+step μ,ν)*(U (x+step ν,μ))⁻¹*(U (x,ν))⁻¹=1 at hp
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hp)
  · subst ν
    rfl
  · have hp := hU (x,⟨(ν,μ),h⟩)
    change U (x,ν)*U (x+step ν,μ)*(U (x+step μ,ν))⁻¹*(U (x,μ))⁻¹=1 at hp
    exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hp)).symm

/-- One positive link transports its base point and multiplies the fibre on the right. -/
def liftedStep (U : Link d n → E) (μ : Fin d) : Equiv.Perm (Site d n × E) where
  toFun z := (z.1+step μ,z.2*U (z.1,μ))
  invFun z := (z.1-step μ,z.2*(U (z.1-step μ,μ))⁻¹)
  left_inv z := by simp only [add_sub_cancel_right,mul_inv_cancel_right,Prod.mk.eta]
  right_inv z := by simp only [sub_add_cancel,Prod.mk.eta,inv_mul_cancel_right]

/-- Flatness makes the actual lifted coordinate shifts commute. -/
lemma liftedStep_commute (U : Link d n → E)
    (hU : ∀p : Plaquette d n,holonomy (fun i => U (linkAt p i))=1)
    (μ ν : Fin d) : Commute (liftedStep U μ) (liftedStep U ν) := by
  apply Equiv.ext
  intro z
  change (z.1+step ν+step μ,z.2*U (z.1,ν)*U (z.1+step ν,μ))=
    (z.1+step μ+step ν,z.2*U (z.1,μ)*U (z.1+step μ,ν))
  rw [add_right_comm z.1 (step ν) (step μ),mul_assoc,mul_assoc,
    plaquette_exchange U hU z.1 ν μ]

/-- The full integer transport action constructed from the commuting lifted shifts. -/
def transportAction (U : Link d n → E)
    (hU : ∀p : Plaquette d n,holonomy (fun i => U (linkAt p i))=1) :
    (Fin d → Multiplicative ℤ) →* Equiv.Perm (Site d n × E) :=
  MonoidHom.noncommPiCoprod (fun μ => zpowersHom _ (liftedStep U μ))
    (fun μ ν _ _a _b => (liftedStep_commute U hU μ ν).zpow_zpow _ _)

lemma transportAction_single (U : Link d n → E)
    (hU : ∀p : Plaquette d n,holonomy (fun i => U (linkAt p i))=1)
    (μ : Fin d) (k : Multiplicative ℤ) :
    transportAction U hU (Pi.mulSingle μ k)=(liftedStep U μ)^k.toAdd := by
  simp [transportAction]

lemma transportAction_commute (U : Link d n → E)
    (hU : ∀p : Plaquette d n,holonomy (fun i => U (linkAt p i))=1)
    (a b : Fin d → Multiplicative ℤ) : Commute (transportAction U hU a) (transportAction U hU b) := by
  change _*_=_*_
  rw [←map_mul,←map_mul,mul_comm a b]

lemma liftedStep_pow_base (U : Link d n → E) (μ : Fin d) (k : ℕ)
    (z : Site d n × E) : (((liftedStep U μ)^k) z).1=z.1+k • step μ := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Equiv.Perm.mul_apply,ih]
    change z.1+step μ+k • step μ=z.1+(k+1) • step μ
    rw [add_nsmul,one_nsmul]
    abel

lemma liftedStep_zpow_base (U : Link d n → E) (μ : Fin d) (k : ℤ)
    (z : Site d n × E) : (((liftedStep U μ)^k) z).1=z.1+k • step μ := by
  cases k with
  | ofNat k =>
    change (((liftedStep U μ)^(k : ℤ)) z).1=z.1+(k : ℤ) • step μ
    simpa only [zpow_natCast,natCast_zsmul] using liftedStep_pow_base U μ k z
  | negSucc k =>
    rw [zpow_negSucc]
    have hh := liftedStep_pow_base U μ (k+1) (((liftedStep U μ)^(k+1))⁻¹ z)
    change (((liftedStep U μ)^(k+1)) (((liftedStep U μ)^(k+1)).symm z)).1=_ at hh
    rw [Equiv.apply_symm_apply] at hh
    rw [negSucc_zsmul]
    simpa only [sub_eq_add_neg] using eq_sub_iff_add_eq.mpr hh.symm

lemma transportAction_base (U : Link d n → E)
    (hU : ∀p : Plaquette d n,holonomy (fun i => U (linkAt p i))=1)
    (k : Fin d → Multiplicative ℤ) (z : Site d n × E) :
    (transportAction U hU k z).1=z.1+(fun μ => ((k μ).toAdd : ZMod (n+3))) := by
  have hs (s : Finset (Fin d)) : ∀ hc z,
      (s.noncommProd (fun μ => (liftedStep U μ)^(k μ).toAdd) hc z).1=
        z.1+∑ μ∈s,(k μ).toAdd • step μ := by
    induction s using Finset.induction_on with
    | empty => intro hc z; simp
    | @insert μ s hμ ih =>
      intro hc z
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hμ,Equiv.Perm.mul_apply,
        liftedStep_zpow_base,ih,Finset.sum_insert hμ]
      abel
  change (univ.noncommProd (fun μ => (liftedStep U μ)^(k μ).toAdd)
    (fun μ _ ν _ _ => (liftedStep_commute U hU μ ν).zpow_zpow _ _) z).1=_
  rw [hs]
  congr 1
  funext ν
  simp [Finset.sum_apply,step,zsmul_eq_mul]

private def fibreLeft (r : E) : Equiv.Perm (Site d n × E) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft r)

private lemma liftedStep_fibreLeft (U : Link d n → E) (μ : Fin d) (r : E) :
    Commute (liftedStep U μ) (fibreLeft (d:=d) (n:=n) r) := by
  apply Equiv.ext
  intro z
  change (z.1+step μ,(r*z.2)*U (z.1,μ))=(z.1+step μ,r*(z.2*U (z.1,μ)))
  rw [mul_assoc]

private lemma transportAction_fibreLeft (U : Link d n → E)
    (hU : ∀p : Plaquette d n,holonomy (fun i => U (linkAt p i))=1)
    (k : Fin d → Multiplicative ℤ) (r : E) :
    Commute (transportAction U hU k) (fibreLeft (d:=d) (n:=n) r) := by
  change Commute (univ.noncommProd (fun μ => (liftedStep U μ)^(k μ).toAdd)
    (fun μ _ ν _ _ => (liftedStep_commute U hU μ ν).zpow_zpow _ _)) _
  apply Finset.noncommProd_induction _ _ _ (fun σ => Commute σ (fibreLeft (d:=d) (n:=n) r))
  · intro a b ha hb
    exact ha.mul_left hb
  · exact Commute.one_left _
  · intro μ _
    exact (liftedStep_fibreLeft U μ r).zpow_left _

lemma transportAction_mul_left (U : Link d n → E)
    (hU : ∀p : Plaquette d n,holonomy (fun i => U (linkAt p i))=1)
    (k : Fin d → Multiplicative ℤ) (x : Site d n) (a r : E) :
    transportAction U hU k (x,r*a)=
      ((transportAction U hU k (x,a)).1,r*(transportAction U hU k (x,a)).2) := by
  have hh := congrArg (fun σ : Equiv.Perm (Site d n × E) => σ (x,a))
    (transportAction_fibreLeft U hU k r).eq
  exact hh

/-- The coordinate-valued integer lift of a torus site. -/
def siteLift (x : Site d n) : Fin d → Multiplicative ℤ :=
  fun μ => Multiplicative.ofAdd ((x μ).val : ℤ)

/-- One complete coordinate period in the integer transport domain. -/
def periodVector (μ : Fin d) : Fin d → Multiplicative ℤ :=
  Pi.mulSingle μ (Multiplicative.ofAdd (n+3 : ℤ))

lemma siteLift_step (x : Site d n) (μ : Fin d) :
    Pi.mulSingle μ (Multiplicative.ofAdd (1 : ℤ))*siteLift x=
      siteLift (x+step μ)*(if (x μ).val+1=n+3 then periodVector (n:=n) μ else 1) := by
  funext ν
  by_cases hν : ν=μ
  · subst ν
    by_cases hw : (x μ).val+1=n+3
    · simp only [Pi.mul_apply,Pi.mulSingle_eq_same,siteLift,hw,ite_true,periodVector,
        Pi.add_apply,step]
      change (1 : ℤ)+((x μ).val : ℤ)=(((x μ+1).val : ℕ) : ℤ)+(n+3 : ℤ)
      rw [SU2WilsonAveragedSeams.val_add_one]
      simp only [hw,ite_true,Nat.cast_zero,zero_add]
      exact_mod_cast (by omega : 1+(x μ).val=n+3)
    · simp only [Pi.mul_apply,Pi.mulSingle_eq_same,siteLift,hw,ite_false,
        Pi.one_apply,Pi.add_apply,step]
      change (1 : ℤ)+((x μ).val : ℤ)=(((x μ+1).val : ℕ) : ℤ)+0
      rw [SU2WilsonAveragedSeams.val_add_one]
      simp only [hw,ite_false,Nat.cast_add,Nat.cast_one,add_zero]
      omega
  · by_cases hw : (x μ).val+1=n+3
    · rw [ite_eq_left hw]
      simp [siteLift,periodVector,step,hν]
    · rw [ite_eq_right hw]
      simp [siteLift,step,hν]

/-- The based frame obtained by transporting the unit fibre from the origin. -/
def gaugeFrame (U : Link d n → E)
    (hU : ∀p : Plaquette d n,holonomy (fun i => U (linkAt p i))=1) (x : Site d n) : E :=
  (transportAction U hU (siteLift x) (0,1)).2

/-- The full-period ordered holonomy based at the origin. -/
def fundamentalHolonomy (U : Link d n → E)
    (hU : ∀p : Plaquette d n,holonomy (fun i => U (linkAt p i))=1) (μ : Fin d) : E :=
  (transportAction U hU (periodVector (n:=n) μ) (0,1)).2

lemma transportAction_siteLift (U : Link d n → E)
    (hU : ∀p : Plaquette d n,holonomy (fun i => U (linkAt p i))=1) (x : Site d n) :
    transportAction U hU (siteLift x) (0,1)=(x,gaugeFrame U hU x) := by
  apply Prod.ext
  · rw [transportAction_base]
    simp [siteLift]
  · rfl

lemma transportAction_period_base (U : Link d n → E)
    (hU : ∀p : Plaquette d n,holonomy (fun i => U (linkAt p i))=1)
    (μ : Fin d) (z : Site d n × E) :
    (transportAction U hU (periodVector (n:=n) μ) z).1=z.1 := by
  rw [transportAction_base]
  suffices (fun ν => (((periodVector (n:=n) μ ν).toAdd : ℤ) : ZMod (n+3)))=0 by rw [this,add_zero]
  funext ν
  by_cases h : ν=μ
  · subst ν
    simp only [periodVector,Pi.mulSingle_eq_same]
    change ((n+3 : ℤ) : ZMod (n+3))=0
    simpa only [Int.cast_add,Int.cast_natCast,Int.cast_ofNat,Nat.cast_add,Nat.cast_ofNat] using
      (ZMod.natCast_self (n+3))
  · simp [periodVector,h]

lemma transportAction_period (U : Link d n → E)
    (hU : ∀p : Plaquette d n,holonomy (fun i => U (linkAt p i))=1)
    (μ : Fin d) (r : E) :
    transportAction U hU (periodVector (n:=n) μ) (0,r)=(0,r*fundamentalHolonomy U hU μ) := by
  have hh := transportAction_mul_left U hU (periodVector (n:=n) μ) 0 1 r
  simpa only [mul_one,transportAction_period_base,fundamentalHolonomy] using hh

lemma transportAction_siteLift_mul (U : Link d n → E)
    (hU : ∀p : Plaquette d n,holonomy (fun i => U (linkAt p i))=1)
    (x : Site d n) (r : E) :
    transportAction U hU (siteLift x) (0,r)=(x,r*gaugeFrame U hU x) := by
  have hh := transportAction_mul_left U hU (siteLift x) 0 1 r
  simpa only [mul_one,transportAction_siteLift] using hh

/-- The actual fundamental holonomies commute, without a centrality assumption. -/
lemma fundamentalHolonomy_commute (U : Link d n → E)
    (hU : ∀p : Plaquette d n,holonomy (fun i => U (linkAt p i))=1)
    (μ ν : Fin d) : Commute (fundamentalHolonomy U hU μ) (fundamentalHolonomy U hU ν) := by
  have hh := congrArg (fun σ : Equiv.Perm (Site d n × E) => (σ (0,1)).2)
    (transportAction_commute U hU (periodVector (n:=n) μ) (periodVector (n:=n) ν)).eq
  simp only [Equiv.Perm.mul_apply,transportAction_period,one_mul] at hh
  exact hh.symm

/-- A seam field retaining the complete fundamental holonomy in each direction. -/
def holonomySeam (h : Fin d → E) : Link d n → E :=
  fun l => if (l.1 l.2).val+1=n+3 then h l.2 else 1

lemma frame_link (U : Link d n → E)
    (hU : ∀p : Plaquette d n,holonomy (fun i => U (linkAt p i))=1)
    (x : Site d n) (μ : Fin d) :
    gaugeFrame U hU x*U (x,μ)=holonomySeam (fundamentalHolonomy U hU) (x,μ)*gaugeFrame U hU (x+step μ) := by
  have hv := siteLift_step x μ
  have hh := congrArg (fun k => (transportAction U hU k (0,1)).2) hv
  simp only [map_mul,Equiv.Perm.mul_apply,transportAction_single,
    show (Multiplicative.ofAdd (1 : ℤ)).toAdd=1 from rfl,zpow_one,
    transportAction_siteLift] at hh
  change gaugeFrame U hU x*U (x,μ)=
    (transportAction U hU (siteLift (x+step μ))
      (transportAction U hU (if (x μ).val+1=n+3 then periodVector (n:=n) μ else 1) (0,1))).2 at hh
  by_cases hw : (x μ).val+1=n+3
  · simpa only [hw,ite_true,transportAction_period,one_mul,transportAction_siteLift_mul,
      holonomySeam] using hh
  · simpa only [hw,ite_false,map_one,Equiv.Perm.one_apply,transportAction_siteLift,
      holonomySeam,one_mul] using hh

/-- Every flat field has its exact based gauge normal form, including nontrivial winding. -/
theorem gaugeAct_eq_holonomySeam (U : Link d n → E)
    (hU : ∀p : Plaquette d n,holonomy (fun i => U (linkAt p i))=1) :
    WilsonDyadicGeometry.gaugeAct (gaugeFrame U hU) U=holonomySeam (fundamentalHolonomy U hU) := by
  funext l
  change gaugeFrame U hU l.1*U l*(gaugeFrame U hU (l.1+step l.2))⁻¹=_
  rw [frame_link U hU l.1 l.2,mul_inv_cancel_right]

/-- The transport gauge is based at the identity fibre at the origin. -/
lemma gaugeFrame_zero (U : Link d n → E)
    (hU : ∀p : Plaquette d n,holonomy (fun i => U (linkAt p i))=1) :
    gaugeFrame U hU 0=1 := by
  have hs : siteLift (0 : Site d n)=1 := by funext μ;rfl
  simp [gaugeFrame,hs]

/-- Every flat group-valued torus field is gauge equivalent to commuting holonomy seams. -/
theorem exists_commuting_holonomySeam (U : Link d n → E)
    (hU : ∀p : Plaquette d n,holonomy (fun i => U (linkAt p i))=1) :
    ∃g : Site d n → E, ∃h : Fin d → E,
      g 0=1 ∧ (∀μ ν,Commute (h μ) (h ν)) ∧
      WilsonDyadicGeometry.gaugeAct g U=holonomySeam h :=
  ⟨gaugeFrame U hU,fundamentalHolonomy U hU,gaugeFrame_zero U hU,fundamentalHolonomy_commute U hU,gaugeAct_eq_holonomySeam U hU⟩

lemma liftedStep_pow_origin (U : Link d n → E) (μ : Fin d) (k : ℕ) :
    ((liftedStep U μ)^k) (0,1)=
      (k • step μ,((List.range k).map (fun r => U (r • step μ,μ))).prod) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih]
    change (k • step μ+step μ,((List.range k).map (fun r => U (r • step μ,μ))).prod*
      U (k • step μ,μ))=_
    simp only [List.range_succ,List.map_append,List.prod_append,List.map_singleton,
      List.prod_cons,List.prod_nil,mul_one,add_nsmul,one_nsmul]

/-- Each retained holonomy is the actual ordered product of all links along its coordinate circle. -/
theorem fundamentalHolonomy_eq_ordered_product (U : Link d n → E)
    (hU : ∀p : Plaquette d n,holonomy (fun i => U (linkAt p i))=1) (μ : Fin d) :
    fundamentalHolonomy U hU μ=((List.range (n+3)).map (fun r => U (r • step μ,μ))).prod := by
  unfold fundamentalHolonomy periodVector
  rw [transportAction_single]
  change (((liftedStep U μ)^((n+3 : ℕ) : ℤ)) (0,1)).2=_
  rw [zpow_natCast,liftedStep_pow_origin]

lemma holonomySeam_transverse (h : Fin d → E) (x : Site d n) (μ ν : Fin d) (hμν : ν≠μ) :
    holonomySeam h (x+step μ,ν)=holonomySeam h (x,ν) := by
  simp only [holonomySeam,Pi.add_apply,step,ite_eq_right hμν,add_zero]

/-- Every commuting seam family defines a flat torus field. -/
theorem holonomySeam_flat (h : Fin d → E) (hc : ∀μ ν,Commute (h μ) (h ν))
    (p : Plaquette d n) : holonomy (fun i => holonomySeam h (linkAt p i))=1 := by
  change holonomySeam h (p.1,p.2.1.1)*holonomySeam h (p.1+step p.2.1.1,p.2.1.2)*
    (holonomySeam h (p.1+step p.2.1.2,p.2.1.1))⁻¹*(holonomySeam h (p.1,p.2.1.2))⁻¹=1
  rw [holonomySeam_transverse h p.1 _ _ (ne_of_lt p.2.2).symm,
    holonomySeam_transverse h p.1 _ _ (ne_of_lt p.2.2)]
  have hh : Commute (holonomySeam h (p.1,p.2.1.1)) (holonomySeam h (p.1,p.2.1.2)) := by
    unfold holonomySeam
    split_ifs <;> first | exact hc _ _ | exact Commute.one_left _ | exact Commute.one_right _
  rw [hh.eq]
  group

end Mettapedia.QuantumTheory.YangMills.WilsonFlatGauge
