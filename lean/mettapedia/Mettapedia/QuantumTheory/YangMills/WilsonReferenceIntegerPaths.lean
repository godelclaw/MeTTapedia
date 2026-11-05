/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonReferenceTangentLift
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Full integer paths through the scale-two reference

The reference lift transports the fine displacement `2*r+delta-epsilon`
from corner epsilon to corner delta exactly along the coarse displacement
r. This holds for every group and background, including negative steps
and unreduced windings. The corresponding absolutely summable covariant
filters reindex exactly into the physical free-root channels.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonReferenceIntegerPaths
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock MaxwellAveragedBlock
open WilsonBlockGauge SU2WilsonAveragedFourier SU2WilsonAveragedPaths WilsonKineticReference
open WilsonKineticWinding

lemma doubleSite_zsmul {d n : ℕ} (z : ℤ) (x : Site d n) :
    doubleSite (z • x)=z • doubleSite x := by
  funext i
  exact map_zsmul (doubleCoordinate n) z (x i)

lemma cellPoint_two_zsmul {n : ℕ} (x : Site 4 n) (ε : Cell.Corner) (μ : Fin 4) (z : ℤ) :
    cellPoint (x+z • step μ) ε=cellPoint x ε+(2*z) • step μ := by
  simp only [cellPoint,doubleSite_add,doubleSite_zsmul,doubleSite_step,smul_add,mul_smul,two_smul]
  abel

lemma referenceLift_pair {n : ℕ} {E : Type*} [Group E]
    (U : Link 4 n→E) (x : Site 4 (doubleIndex n)) (μ : Fin 4) :
    referenceLift U (x,μ)*referenceLift U (x+step μ,μ)=U (lowerSite x,μ) := by
  simp only [referenceLift,parity_add_step,SU2WilsonAveragedFourier.flip,Function.update_self,lowerSite_add_step]
  generalize h : parity x μ = e
  fin_cases e <;> simp

lemma walk_replicate_reference_even {n : ℕ} {E : Type*} [Group E]
    (U : Link 4 n→E) (x : Site 4 n) (ε : Cell.Corner) (μ : Fin 4) (k : ℕ) :
    walk (referenceLift U) (cellPoint x ε) (List.replicate (2*k) μ)=
      walk U x (List.replicate k μ) := by
  induction k generalizing x with
  | zero => simp [walk]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,List.replicate_succ,List.replicate_succ]
    simp only [walk,←mul_assoc,referenceLift_pair,lowerSite_cellPoint]
    rw [←cellPoint_step,ih]
    rfl

lemma axisTransport_reference_even {n : ℕ} {E : Type*} [Group E]
    (U : Link 4 n→E) (x : Site 4 n) (ε : Cell.Corner) (μ : Fin 4) (z : ℤ) :
    axisTransport (referenceLift U) (cellPoint x ε) μ (2*z)=axisTransport U x μ z := by
  by_cases hz : z<0
  · have h2 : 2*z<0 := by omega
    simp only [axisTransport,hz,h2,ite_true,Int.natAbs_mul,show Int.natAbs 2=2 by decide]
    rw [←cellPoint_two_zsmul,walk_replicate_reference_even]
  · have h2 : ¬2*z<0 := by omega
    simp only [axisTransport,hz,h2,ite_false,Int.natAbs_mul,show Int.natAbs 2=2 by decide,
      walk_replicate_reference_even]

lemma walk_replicate_append_one {n : ℕ} {E : Type*} [Group E]
    (U : Link 4 n→E) (x : Site 4 n) (μ : Fin 4) (k : ℕ) :
    walk U x (List.replicate (k+1) μ)=walk U x (List.replicate k μ)*U (x+k • step μ,μ) := by
  induction k generalizing x with
  | zero => simp [walk]
  | succ k ih =>
    change U (x,μ)*walk U (x+step μ) (List.replicate (k+1) μ)=
      (U (x,μ)*walk U (x+step μ) (List.replicate k μ))*U (x+(k+1) • step μ,μ)
    rw [ih]
    rw [show x+step μ+k • step μ=x+(k+1) • step μ by module]
    exact (mul_assoc _ _ _).symm

lemma axisTransport_nat {n : ℕ} {E : Type*} [Group E]
    (U : Link 4 n→E) (x : Site 4 n) (μ : Fin 4) (k : ℕ) :
    axisTransport U x μ (k:ℤ)=walk U x (List.replicate k μ) := by
  simp [axisTransport]

lemma axisTransport_neg_nat {n : ℕ} {E : Type*} [Group E]
    (U : Link 4 n→E) (x : Site 4 n) (μ : Fin 4) (k : ℕ) :
    axisTransport U x μ (-(k:ℤ))=(walk U (x-(k • step μ)) (List.replicate k μ))⁻¹ := by
  cases k with
  | zero => simp [axisTransport,walk]
  | succ k =>
    unfold axisTransport
    rw [ite_eq_left (by omega),Int.natAbs_neg,Int.natAbs_natCast]
    rw [neg_smul,Nat.cast_smul_eq_nsmul,←sub_eq_add_neg]


lemma axisTransport_step {n : ℕ} {E : Type*} [Group E]
    (U : Link 4 n→E) (x : Site 4 n) (μ : Fin 4) (z : ℤ) :
    axisTransport U x μ (z+1)=axisTransport U x μ z*U (x+z • step μ,μ) := by
  cases z with
  | ofNat k =>
    change axisTransport U x μ ((k:ℤ)+1)=axisTransport U x μ (k:ℤ)*U (x+(k:ℤ) • step μ,μ)
    rw [show (k:ℤ)+1=((k+1:ℕ):ℤ) by omega,axisTransport_nat,axisTransport_nat,
      walk_replicate_append_one]
    rfl
  | negSucc k =>
    rw [show (Int.negSucc k+1:ℤ)=-(k:ℤ) by omega,
      show Int.negSucc k=-((k+1:ℕ):ℤ) by omega,axisTransport_neg_nat,axisTransport_neg_nat]
    simp only [neg_smul,Nat.cast_smul_eq_nsmul,←sub_eq_add_neg,List.replicate_succ,walk,mul_inv_rev]
    rw [show x-(k+1) • step μ+step μ=x-k • step μ by module]
    group

lemma axisTransport_pred {n : ℕ} {E : Type*} [Group E]
    (U : Link 4 n→E) (x : Site 4 n) (μ : Fin 4) (z : ℤ) :
    axisTransport U x μ (z-1)=axisTransport U x μ z*(U (x+(z-1) • step μ,μ))⁻¹ := by
  have h := axisTransport_step U x μ (z-1)
  rw [show z-1+1=z by ring] at h
  rw [h]
  group

lemma referenceLift_before_odd {n : ℕ} {E : Type*} [Group E]
    (U : Link 4 n→E) (x : Site 4 (doubleIndex n)) (μ : Fin 4) (hx : parity x μ=1) :
    referenceLift U (x-step μ,μ)=1 := by
  have hp := congrFun (parity_add_step n (x-step μ) μ) μ
  rw [show x-step μ+step μ=x by abel,hx] at hp
  simp only [SU2WilsonAveragedFourier.flip,Function.update_self] at hp
  have hz : parity (x-step μ) μ=0 := by
    generalize h : parity (x-step μ) μ = e at hp ⊢
    fin_cases e
    · rfl
    · norm_num at hp
  simp only [referenceLift,hz,Fin.zero_ne_one,ite_false]

lemma axisTransport_reference_corner {n : ℕ} {E : Type*} [Group E]
    (U : Link 4 n→E) (x : Site 4 n) (ε : Cell.Corner) (δ : Fin 2) (μ : Fin 4) (z : ℤ) :
    axisTransport (referenceLift U) (cellPoint x ε) μ (2*z+(δ.val:ℤ)-(ε μ).val)=
      axisTransport U x μ z := by
  generalize he : ε μ=e
  fin_cases e <;> fin_cases δ
  · simpa using axisTransport_reference_even U x ε μ z
  · norm_num only [Fin.val_zero,Fin.val_one,Int.natCast_one,Int.natCast_zero,sub_zero]
    rw [axisTransport_step,axisTransport_reference_even,←cellPoint_two_zsmul]
    simp [referenceLift,parity_cellPoint,he]
  · norm_num only [Fin.val_zero,Fin.val_one,Int.natCast_one,Int.natCast_zero,add_zero]
    rw [axisTransport_pred,axisTransport_reference_even]
    have hp : cellPoint x ε+(2*z-1) • step μ=cellPoint (x+z • step μ) ε-step μ := by
      rw [cellPoint_two_zsmul]
      module
    rw [hp,referenceLift_before_odd U _ μ (by rw [parity_cellPoint]; apply Fin.ext; simpa using congrArg Fin.val he)]
    simp
  · convert axisTransport_reference_even U x ε μ z using 1; simp


/-- The unreduced fine displacement between the two chosen cell corners. -/
def cellDisplacement (ε δ : Cell.Corner) (r : Fin 4→ℤ) : Fin 4→ℤ :=
  fun i=>2*r i+(δ i).val-(ε i).val

/-- The corner after the first `t` coordinate segments have been traversed. -/
def partialCorner (ε δ : Cell.Corner) (t : ℕ) : Cell.Corner :=
  fun i=>if i.val<t then δ i else ε i

lemma integerPoint_reference {n : ℕ} (x : Site 4 n) (ε δ : Cell.Corner)
    (r : Fin 4→ℤ) (t : ℕ) :
    integerPoint (cellPoint x ε) (cellDisplacement ε δ r) t=
      cellPoint (integerPoint x r t) (partialCorner ε δ t) := by
  funext i
  by_cases hi : i.val<t
  · simp only [integerPoint,cellPoint,Pi.add_apply,doubleSite,cellOffset,partialCorner,hi,ite_true,
      map_add,doubleCoordinate_intCast,cellDisplacement,Int.cast_sub,Int.cast_add,Int.cast_mul,
      Int.cast_ofNat,Int.cast_natCast]
    ring
  · simp [integerPoint,cellPoint,cellOffset,doubleSite,partialCorner,hi]

lemma cellPoint_add_displacement {n : ℕ} (x : Site 4 n) (ε δ : Cell.Corner)
    (r : Fin 4→ℤ) :
    cellPoint x ε+residue (doubleIndex n) (cellDisplacement ε δ r)=
      cellPoint (x+residue n r) δ := by
  have h:=integerPoint_reference x ε δ r 4
  have hc : partialCorner ε δ 4=δ := by
    funext i
    simp only [partialCorner,i.isLt,ite_true]
  simpa only [integerPoint_four,hc] using h

lemma axisTransport_integerPoint_reference {n : ℕ} {E : Type*} [Group E]
    (U : Link 4 n→E) (x : Site 4 n) (ε δ : Cell.Corner) (r : Fin 4→ℤ) (μ : Fin 4) :
    axisTransport (referenceLift U)
      (integerPoint (cellPoint x ε) (cellDisplacement ε δ r) μ.val) μ
      (cellDisplacement ε δ r μ)=axisTransport U (integerPoint x r μ.val) μ (r μ) := by
  rw [integerPoint_reference]
  have h:=axisTransport_reference_corner U (integerPoint x r μ.val)
    (partialCorner ε δ μ.val) (δ μ) μ (r μ)
  simpa only [partialCorner,lt_self_iff_false,ite_false,cellDisplacement] using h

/-- Reference lifting preserves the ordered signed path exactly, including every winding. -/
theorem integerConnector_reference {n : ℕ} {E : Type*} [Group E]
    (U : Link 4 n→E) (x : Site 4 n) (ε δ : Cell.Corner) (r : Fin 4→ℤ) :
    integerConnector (referenceLift U) (cellPoint x ε) (cellDisplacement ε δ r)=
      integerConnector U x r := by
  unfold integerConnector
  apply congrArg₂ (·*·)
  · apply congrArg₂ (·*·)
    · apply congrArg₂ (·*·)
      · exact axisTransport_integerPoint_reference U x ε δ r 0
      · exact axisTransport_integerPoint_reference U x ε δ r 1
    · exact axisTransport_integerPoint_reference U x ε δ r 2
  · exact axisTransport_integerPoint_reference U x ε δ r 3


/-- Integer displacements split uniquely into a target corner and an unreduced coarse displacement. -/
def cellIntegerEquiv (ε : Cell.Corner) :
    Cell.Corner×(Fin 4→ℤ) ≃ (Fin 4→ℤ) where
  toFun p:=cellDisplacement ε p.1 p.2
  invFun k:= (fun i=>(Int.divModEquiv 2 (k i+(ε i).val)).2,
    fun i=>(Int.divModEquiv 2 (k i+(ε i).val)).1)
  left_inv p:=by
    apply Prod.ext
    · funext i
      have he : cellDisplacement ε p.1 p.2 i+(ε i).val=
          (Int.divModEquiv 2).symm (p.2 i,p.1 i) := by
        simp only [cellDisplacement,Int.divModEquiv,Equiv.coe_fn_symm_mk]
        ring
      change (Int.divModEquiv 2 (cellDisplacement ε p.1 p.2 i+(ε i).val)).2=p.1 i
      rw [he,Equiv.apply_symm_apply]
    · funext i
      have he : cellDisplacement ε p.1 p.2 i+(ε i).val=
          (Int.divModEquiv 2).symm (p.2 i,p.1 i) := by
        simp only [cellDisplacement,Int.divModEquiv,Equiv.coe_fn_symm_mk]
        ring
      change (Int.divModEquiv 2 (cellDisplacement ε p.1 p.2 i+(ε i).val)).1=p.2 i
      rw [he,Equiv.apply_symm_apply]
  right_inv k:=by
    funext i
    have h:=(Int.divModEquiv 2).symm_apply_apply (k i+(ε i).val)
    change (Int.divModEquiv 2 (k i+(ε i).val)).1*2+
      ((Int.divModEquiv 2 (k i+(ε i).val)).2.val:ℤ)=k i+(ε i).val at h
    change 2*(Int.divModEquiv 2 (k i+(ε i).val)).1+
      ((Int.divModEquiv 2 (k i+(ε i).val)).2.val:ℤ)-(ε i).val=k i
    omega


open scoped Quaternion
open SU2WilsonBlockPilot WilsonKineticWindingOperators WilsonCovariantFourierProduct
open WilsonCovariantEnergy WilsonFlatKineticComparison

lemma cellDisplacement_injective (ε δ : Cell.Corner) : Function.Injective (cellDisplacement ε δ) := by
  intro r s h
  exact (Prod.mk.inj ((cellIntegerEquiv ε).injective h)).2

lemma summable_cellDisplacement (a : (Fin 4→ℤ)→ℝ) (ha : Summable (fun k=>|a k|))
    (ε δ : Cell.Corner) : Summable (fun k=>|a (cellDisplacement ε δ k)|) :=
  ha.comp_injective (cellDisplacement_injective ε δ)

/-- Exact cell reindexing of every absolutely summable covariant fine filter. -/
theorem integerFilter_reference_cell {n : ℕ} (U : Link 4 n→SU2)
    (a : (Fin 4→ℤ)→ℝ) (ha : Summable (fun k=>|a k|))
    (f : WilsonCovariantEnergy.Field (doubleIndex n)) (x : Site 4 n) (ε : Cell.Corner) :
    integerFilter (referenceLift U) a f (cellPoint x ε)=
      ∑δ : Cell.Corner,integerFilter U (fun k=>a (cellDisplacement ε δ k))
        (fun y=>f (cellPoint y δ)) x := by
  let t (k : Fin 4→ℤ) : ℍ[ℝ] :=
    a k • adjointAction (integerConnector (referenceLift U) (cellPoint x ε) k)
      (f (cellPoint x ε+residue (doubleIndex n) k))
  have ht : Summable t := by
    have h:= (Pi.summable.mp (summable_word_series (referenceLift U) a ha coordinateWord f)) (cellPoint x ε)
    simpa only [Pi.smul_apply,coordinateWord_apply,t] using h
  rw [integerFilter_apply _ _ ha]
  change (∑'k,t k)=_
  rw [←(cellIntegerEquiv ε).tsum_eq t]
  have hp : Summable (fun p : Cell.Corner×(Fin 4→ℤ)=>t (cellIntegerEquiv ε p)) :=
    ht.comp_injective (cellIntegerEquiv ε).injective
  rw [hp.tsum_prod,tsum_fintype]
  apply sum_congr rfl
  intro δ _
  rw [integerFilter_apply _ _ (summable_cellDisplacement a ha ε δ)]
  apply tsum_congr
  intro r
  change a (cellDisplacement ε δ r) •
    adjointAction (integerConnector (referenceLift U) (cellPoint x ε) (cellDisplacement ε δ r))
      (f (cellPoint x ε+residue (doubleIndex n) (cellDisplacement ε δ r)))=_
  rw [integerConnector_reference,cellPoint_add_displacement]


open SU2WilsonAveragedAlias SU2WilsonAveragedCartanJets SU2WilsonAveragedRooted SU2WilsonAveragedHaarFrames

/-- Full link-direction multiplier with the physical ordered integer connectors. -/
def linkFilter {n : ℕ} (U : Link 4 n→SU2) (a : Fin 4→Fin 4→(Fin 4→ℤ)→ℝ)
    (f : Link 4 n→ℍ[ℝ]) : Link 4 n→ℍ[ℝ] :=
  fun l=>∑ν,integerFilter U (a l.2 ν) (fun y=>f (y,ν)) l.1

lemma rootFilter_rootCell {n : ℕ} (U : Link 4 n→SU2)
    (a : FreeCell→FreeCell→(Fin 4→ℤ)→ℝ) (f : RootIndex n→ℍ[ℝ])
    (x : Site 4 n) (e : FreeCell) :
    rootFilter U a f ((rootCellEquiv n).symm (x,e))=
      ∑q,integerFilter U (a e q) (rootChannelEquiv n f q) x := by
  have h:=congrFun (congrFun ((rootChannelEquiv n).apply_symm_apply
    (matrixFilter U a (rootChannelEquiv n f))) e) x
  simpa only [rootFilter,rootChannelEquiv_apply,matrixFilter,Fintype.sum_apply] using h

/-- Restricting the covariant fine multiplier to the actual free edges is exactly
its 49-channel cell multiplier, at every retained field. -/
theorem linkFilter_reference_restrict {n : ℕ} (U : Link 4 n→SU2)
    (a : Fin 4→Fin 4→(Fin 4→ℤ)→ℝ)
    (ha : ∀μ ν,Summable (fun k=>|a μ ν k|)) (f : RootIndex n→ℍ[ℝ]) :
    (fun i=>linkFilter (referenceLift U) a (extendFree n f) (freeEdge n i))=
      rootFilter U (fun e q k=>a e.val.2 q.val.2 (cellDisplacement e.val.1 q.val.1 k)) f := by
  funext i
  obtain ⟨⟨x,e⟩,rfl⟩:=(rootCellEquiv n).symm.surjective i
  rw [freeEdge_rootCell,rootFilter_rootCell,linkFilter]
  simp_rw [integerFilter_reference_cell U _ (ha e.val.2 _)]
  rw [Finset.sum_comm]
  let g (q : Cell.Corner×Fin 4) : ℍ[ℝ] :=
    integerFilter U (fun k=>a e.val.2 q.2 (cellDisplacement e.val.1 q.1 k))
      (fun y=>extendFree n f (cellPoint y q.1,q.2)) x
  change (∑δ,∑ν,g (δ,ν))=_
  rw [←Fintype.sum_prod_type,←Fintype.sum_subtype_add_sum_subtype IsCellTree]
  have hz : (∑q : {q : Cell.Corner×Fin 4 // IsCellTree q},g q.val)=0 := by
    apply Finset.sum_eq_zero
    intro q _
    have hf : (fun y=>extendFree n f (cellPoint y q.val.1,q.val.2))=0 := by
      funext y
      apply extendFree_tree
      simpa only [IsTree,IsCellTree,parity_cellPoint] using q.property
    simp only [g,hf,integerFilter_zero,Pi.zero_apply]
  rw [hz,zero_add]
  apply sum_congr rfl
  intro q _
  have hf : (fun y=>extendFree n f (cellPoint y q.val.1,q.val.2))=rootChannelEquiv n f q := by
    funext y
    rw [←freeEdge_rootCell,extendFree_freeEdge,rootChannelEquiv_apply]
  simp only [g,hf]

end Mettapedia.QuantumTheory.YangMills.WilsonReferenceIntegerPaths

