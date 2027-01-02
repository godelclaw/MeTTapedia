import Mettapedia.QuantumTheory.YangMills.WilsonConditionalCoercivity
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStein
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The actual normalized kernel and the positive Wilson reserve

The finite-cell certificate applies to arbitrary retained SU(2) fields by
exact packing of the physical rooted tangents. Both the covariant curl
and the derivative of the ordered sixteen-path mean have their counting
norms preserved. The complete finite-parameter normalized kernel has a
nonnegative path-variance correction at the rooted reference.

The resulting Hessian lower bound concerns the stated Wilson reserve
plus this actual kernel. The logarithmic version includes the exact Haar
chart cost. A generated action's remaining kinetic, winding and remainder
terms, control throughout a chart, spatial weights and sourced regional
normalizers require separate estimates.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset
open scoped Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalReserve
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedRooted
open SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedHessian SU2WilsonAveragedPaths
open SU2WilsonAveragedClassical SU2WilsonAveragedKernel
open WilsonKineticReference SU2WilsonAveragedStiffness
open WilsonConditionalCellCertificate WilsonConditionalCoercivity

private def corner (i : Fin 16) : MaxwellAveragedBlock.Cell 4 :=
  fun μ => ⟨cellBit i.val μ.val,Nat.mod_lt _ (by decide)⟩

private theorem corner_bijective : Function.Bijective corner := by decide +kernel

private noncomputable def cornerEquiv : Fin 16 ≃ MaxwellAveragedBlock.Cell 4 :=
  Equiv.ofBijective corner corner_bijective

private def cellLink (n : Nat) (x : Site 4 n) (e : Fin 64) : Link 4 (doubleIndex n) :=
  (MaxwellAveragedBlock.cellPoint x (corner ⟨e.val/4,by omega⟩),
    ⟨e.val%4,Nat.mod_lt _ (by decide)⟩)

private noncomputable def cellLinkEquiv (n : Nat) : Site 4 n × Fin 64 ≃ Link 4 (doubleIndex n) :=
  (Equiv.prodCongr (Equiv.refl _) ((finProdFinEquiv : Fin 16 × Fin 4 ≃ Fin 64).symm.trans
    (Equiv.prodCongr cornerEquiv (Equiv.refl _)))).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      (Equiv.prodCongr (MaxwellAveragedBlock.cellEquiv 4 n) (Equiv.refl _)))

private theorem cellLinkEquiv_apply (n : Nat) (x : Site 4 n) (e : Fin 64) :
    cellLinkEquiv n (x,e)=cellLink n x e := rfl

private theorem sum_cellLinks {M : Type*} [AddCommMonoid M] (n : Nat)
    (f : Link 4 (doubleIndex n) → M) :
    (∑ x : Site 4 n,∑ e : Fin 64,f (cellLink n x e))=∑ e,f e := by
  have h := (cellLinkEquiv n).sum_comp f
  simpa only [Fintype.sum_prod_type,cellLinkEquiv_apply] using h

private theorem freeEdge_lt : ∀ i : Fin 49,freeEdge i.val<64 := by decide +kernel
private theorem freeEdge_not_tree : ∀ i : Fin 49,treeEdge (freeEdge i.val)=false := by decide +kernel

private abbrev FreeCellEdge := {e : Fin 64 // treeEdge e.val=false}
private def freeCell (i : Fin 49) : FreeCellEdge :=
  ⟨⟨freeEdge i.val,freeEdge_lt i⟩,freeEdge_not_tree i⟩

private theorem freeCell_bijective : Function.Bijective freeCell := by decide +kernel

private noncomputable def freeCellEquiv : Fin 49 ≃ FreeCellEdge :=
  Equiv.ofBijective freeCell freeCell_bijective

private theorem parity_cellPoint (n : Nat) (x : Site 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    WilsonMaxwellBlock.parity (MaxwellAveragedBlock.cellPoint x ε)=ε := by
  funext μ
  apply Fin.ext
  change (MaxwellAveragedBlock.cellPoint x ε μ).val%2=(ε μ).val
  rw [MaxwellAveragedBlock.val_cellPoint]
  simp [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt (ε μ).isLt]

private theorem cellLink_isTree (n : Nat) (x : Site 4 n) (e : Fin 64) :
    IsTree (cellLink n x e) ↔ treeEdge e.val=true := by
  unfold IsTree
  dsimp only [cellLink]
  rw [parity_cellPoint]
  fin_cases e <;> decide +kernel


private theorem flipCell_lt (v : Fin 16) (μ : Fin 4) : flipCell v.val μ.val<16 := by
  fin_cases v <;> fin_cases μ <;> decide +kernel

private def flipCorner (v : Fin 16) (μ : Fin 4) : Fin 16 :=
  ⟨flipCell v.val μ.val,flipCell_lt v μ⟩

private def ownCount (μ : Fin 4) (i : Fin 49) : Nat :=
  ∑ v : Fin 16,
    ((if freeEdge i.val=4*v.val+μ.val then 1 else 0)+
    (if cellBit v.val μ.val=0 ∧ freeEdge i.val=4*(flipCorner v μ).val+μ.val then 1 else 0))

private def shiftedCount (μ : Fin 4) (i : Fin 49) : Nat :=
  ∑ v : Fin 16,
    if ¬cellBit v.val μ.val=0 ∧ freeEdge i.val=4*(flipCorner v μ).val+μ.val then 1 else 0

private theorem ownCount_correct : ∀ μ : Fin 4,∀ i : Fin 49, ownCount μ i=
    if freeEdge i.val%4=μ.val then if cellBit (freeEdge i.val/4) μ.val=0 then 1 else 2 else 0 := by
  decide +kernel

private theorem shiftedCount_correct : ∀ μ : Fin 4,∀ i : Fin 49, shiftedCount μ i=
    if freeEdge i.val%4=μ.val ∧ cellBit (freeEdge i.val/4) μ.val=0 then 1 else 0 := by
  decide +kernel

private theorem plane_bounds (p : Fin 6) :
    (plane p.val).1<4 ∧ (plane p.val).2<4 ∧ (plane p.val).1<(plane p.val).2 := by
  fin_cases p <;> decide +kernel

private def cellPlane (p : Fin 6) : Plane 4 :=
  ⟨(⟨(plane p.val).1,(plane_bounds p).1⟩,⟨(plane p.val).2,(plane_bounds p).2.1⟩),
    (plane_bounds p).2.2⟩

private theorem cellPlane_bijective : Function.Bijective cellPlane := by decide +kernel

private def cellPlaneEquiv : Fin 6 ≃ Plane 4 := Equiv.ofBijective cellPlane cellPlane_bijective

private def cellPlaquette (n : Nat) (x : Site 4 n) (r : Fin 96) : Plaquette 4 (doubleIndex n) :=
  (MaxwellAveragedBlock.cellPoint x (corner ⟨r.val%16,Nat.mod_lt _ (by decide)⟩),
    cellPlane ⟨r.val/16,by omega⟩)

open scoped Classical

private theorem rootedExtension_tree {E : Type*} [Zero E] (n : Nat) (a : RootIndex n → E)
    (e : Link 4 (doubleIndex n)) (he : IsTree e) : rootedExtension n a e=0 := by
  obtain ⟨z,rfl⟩ := (blockIndexEquiv 4 n).surjective e
  rcases z with (l|l)|j
  · simp only [rootedExtension,Equiv.symm_apply_apply]
  · simp only [rootedExtension,Equiv.symm_apply_apply]
    exact False.elim (not_isTree_second l (by simpa only [blockIndexEquiv_second] using he))
  · simp only [rootedExtension,Equiv.symm_apply_apply]
    have hj : IsTree j.val := by simpa only [blockIndexEquiv_unused] using he
    rw [dite_eq_left hj]

private theorem sum_freeCell {M : Type*} [AddCommMonoid M] (f : Fin 64 → M)
    (ht : ∀ e,treeEdge e.val=true → f e=0) :
    (∑ e : Fin 64,f e)=∑ i : Fin 49,f (freeCell i).val := by
  classical
  rw [←Fintype.sum_subtype_add_sum_subtype (fun e : Fin 64 => treeEdge e.val=false) f]
  have hz : (∑ e : {e : Fin 64 // ¬treeEdge e.val=false},f e.val)=0 := by
    apply Finset.sum_eq_zero
    intro e _
    apply ht
    cases h : treeEdge e.val.val with
    | false => exact False.elim (e.property h)
    | true => rfl
  rw [hz,add_zero]
  exact ((freeCellEquiv).sum_comp (fun e : FreeCellEdge => f e.val)).symm

private theorem sum_cellFree {M : Type*} [AddCommMonoid M] (n : Nat)
    (f : Link 4 (doubleIndex n) → M) (ht : ∀ e,IsTree e → f e=0) :
    (∑ x : Site 4 n,∑ i : Fin 49,f (cellLink n x (freeCell i).val))=∑ e,f e := by
  calc
    _ = ∑ x : Site 4 n,∑ e : Fin 64,f (cellLink n x e) := by
      apply Finset.sum_congr rfl
      intro x _
      symm
      apply sum_freeCell
      intro e he
      exact ht _ ((cellLink_isTree n x e).mpr he)
    _ = _ := sum_cellLinks n f

private theorem packed_rooted_mass {E : Type*} [NormedAddCommGroup E]
    (n : Nat) (a : RootIndex n → E) :
    (∑ x : Site 4 n,∑ i : Fin 49,‖rootedExtension n a (cellLink n x (freeCell i).val)‖^2)=
      ∑ i,‖a i‖^2 := by
  calc
    _ = ∑ e : Link 4 (doubleIndex n),‖rootedExtension n a e‖^2 := by
      apply sum_cellFree n (fun e => ‖rootedExtension n a e‖^2)
      intro e he
      rw [rootedExtension_tree n a e he,norm_zero,zero_pow (by decide : 2≠0)]
    _ = _ := rootedExtension_mass n a


private abbrev Space (n : Nat) := PiLp 2 (fun _ : Site 4 n => ℍ)

private def fieldTransport {X : Type*} [Fintype X] (σ : X ≃ X) (R : X → ℍ →ₗᵢ[ℝ] ℍ) :
    PiLp 2 (fun _ : X => ℍ) →ₗᵢ[ℝ] PiLp 2 (fun _ : X => ℍ) where
  toFun a := WithLp.toLp 2 (fun x => R x (a (σ x)))
  map_add' a b := by
    apply PiLp.ext
    intro x
    change R x (a (σ x)+b (σ x))=R x (a (σ x))+R x (b (σ x))
    exact (R x).map_add _ _
  map_smul' r a := by
    apply PiLp.ext
    intro x
    change R x (r • a (σ x))=r • R x (a (σ x))
    exact (R x).map_smul _ _
  norm_map' a := by
    change ‖(WithLp.toLp 2 (fun x => R x (a (σ x))) : PiLp 2 (fun _ : X => ℍ))‖=‖a‖
    have h : ‖(WithLp.toLp 2 (fun x => R x (a (σ x))) : PiLp 2 (fun _ : X => ℍ))‖^2=‖a‖^2 := by
      simp only [PiLp.norm_sq_eq_of_L2,PiLp.toLp_apply,LinearIsometry.norm_map]
      exact σ.sum_comp (fun x => ‖a x‖^2)
    nlinarith only [h,norm_nonneg a,
      norm_nonneg (WithLp.toLp 2 (fun x => R x (a (σ x))) : PiLp 2 (fun _ : X => ℍ))]

private def neighbour (n : Nat) (V : Link 4 n → SU2) (μ : Fin 4) : Space n →ₗᵢ[ℝ] Space n :=
  fieldTransport (Equiv.addRight (step μ)) (fun x => adjointQuaternion (V (x,μ)))

private def packedField (n : Nat) (A : Tangent n) (i : Fin 49) : Space n :=
  WithLp.toLp 2 (fun x => rootedExtension n (fun j => imaginary (A j))
    (cellLink n x (freeCell i).val))

private theorem packedField_mass (n : Nat) (A : Tangent n) :
    (∑ i : Fin 49,‖packedField n A i‖^2)=SU2HaarLaplace.coordinateMass A := by
  simp only [packedField,PiLp.norm_sq_eq_of_L2,PiLp.toLp_apply]
  rw [Finset.sum_comm,packed_rooted_mass]
  simp only [norm_imaginary,SU2HaarLaplace.coordinateMass]


private theorem global_cell_bound (n : Nat) (V : Link 4 n → SU2) (A : Tangent n)
    {α t : ℝ} (hα : 4≤α) (ht : t≤1/64) :
    uniformConditionalRate 4*SU2HaarLaplace.coordinateMass A≤
      (1-t)*wilsonReserve*(∑ r,‖WilsonConditionalCoercivity.cellCurl (neighbour n V) (packedField n A) r‖^2)+
      α*(∑ μ,‖WilsonConditionalCoercivity.cellAverage (neighbour n V) (packedField n A) μ‖^2) := by
  have h := WilsonConditionalCoercivity.conditional_rate_tilted_cell_bound hα ht (neighbour n V) (packedField n A)
  simpa only [packedField_mass] using h


private theorem cellPoint_eq_embed (n : Nat) (x : Site 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    MaxwellAveragedBlock.cellPoint x ε=
      WilsonMaxwellBlock.embed x (WilsonMaxwellBlock.Cell.corner ε) := by
  funext i
  simp only [MaxwellAveragedBlock.cellPoint,MaxwellAveragedBlock.cellOffset,
    WilsonMaxwellBlock.embed,doubleSite,Pi.add_apply,WilsonMaxwellBlock.Cell.corner_apply]

private theorem lowerSite_cellPoint (n : Nat) (x : Site 4 n) (ε : MaxwellAveragedBlock.Cell 4) :
    WilsonMaxwellBlock.lowerSite (MaxwellAveragedBlock.cellPoint x ε)=x := by
  rw [cellPoint_eq_embed,WilsonMaxwellBlock.embed_corner_lowerSite]

private theorem referenceLift_cellPoint (n : Nat) (V : Link 4 n → SU2)
    (x : Site 4 n) (v : Fin 16) (μ : Fin 4) :
    referenceLift V (MaxwellAveragedBlock.cellPoint x (corner v),μ)=
      if cellBit v.val μ.val=0 then 1 else V (x,μ) := by
  rw [cellPoint_eq_embed,referenceLift_embed]
  have he : corner v μ=1 ↔ ¬cellBit v.val μ.val=0 := by
    fin_cases v <;> fin_cases μ <;> decide +kernel
  simp only [he,ite_not]

private theorem offset_step (n : Nat) (v : Fin 16) (μ : Fin 4) :
    (MaxwellAveragedBlock.cellOffset (corner v) : Site 4 (doubleIndex n))+step μ=
      if cellBit v.val μ.val=0 then MaxwellAveragedBlock.cellOffset (corner (flipCorner v μ))
      else MaxwellAveragedBlock.cellOffset (corner (flipCorner v μ))+step μ+step μ := by
  fin_cases v <;> fin_cases μ <;> ext i <;> fin_cases i <;>
    norm_num [MaxwellAveragedBlock.cellOffset,corner,flipCorner,flipCell,cellBit,step,Pi.add_apply]

private theorem cellPoint_add_step (n : Nat) (x : Site 4 n) (v : Fin 16) (μ : Fin 4) :
    MaxwellAveragedBlock.cellPoint x (corner v)+step μ=
      if cellBit v.val μ.val=0 then MaxwellAveragedBlock.cellPoint x (corner (flipCorner v μ))
      else MaxwellAveragedBlock.cellPoint (x+step μ) (corner (flipCorner v μ)) := by
  have h := offset_step n v μ
  split_ifs with hb
  · rw [if_pos hb] at h
    simpa only [MaxwellAveragedBlock.cellPoint,add_assoc] using
      congrArg (fun y => doubleSite x+y) h
  · rw [if_neg hb] at h
    rw [MaxwellAveragedBlock.cellPoint_step]
    simpa only [MaxwellAveragedBlock.cellPoint,add_assoc] using
      congrArg (fun y => doubleSite x+y) h

private theorem edge_reconstruction {E : Type*} [AddCommGroup E] (f : Fin 64 → E)
    (ht : ∀ e,treeEdge e.val=true → f e=0) (e : Fin 64) :
    (∑ i : Fin 49,if freeEdge i.val=e.val then f (freeCell i).val else 0)=f e := by
  by_cases he : treeEdge e.val=true
  · rw [ht e he]
    apply Finset.sum_eq_zero
    intro i _
    have hi : freeEdge i.val≠e.val := by
      intro hi
      have h := freeEdge_not_tree i
      rw [hi,he] at h
      contradiction
    simp only [hi,ite_false]
  · have he0 : treeEdge e.val=false := by cases h : treeEdge e.val <;> simp_all
    obtain ⟨i,hi⟩ := freeCellEquiv.surjective (⟨e,he0⟩ : FreeCellEdge)
    have hi0 : (freeCell i).val=e := congrArg Subtype.val hi
    rw [←hi0]
    rw [Finset.sum_eq_single i]
    · simp only [freeCell,ite_true]
    · intro j _ hji
      have hne : freeEdge j.val≠freeEdge i.val := by
        intro hj
        apply hji
        apply freeCell_bijective.injective
        apply Subtype.ext
        exact Fin.ext hj
      simp only [freeCell,hne,ite_false]
    · simp


private theorem packed_edgeValue (n : Nat) (A : Tangent n) (e : Fin 64) (x : Site 4 n) :
    (WilsonConditionalCoercivity.edgeValue (packedField n A) e.val) x=
      rootedExtension n (fun i => SU2WilsonCoordinates.imaginary (A i)) (cellLink n x e) := by
  change (WithLp.ofLp (∑ i : Fin 49,
    if freeEdge i.val=e.val then packedField n A i else 0)) x=_
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply,apply_ite,packedField,WithLp.ofLp_toLp,WithLp.ofLp_zero,Pi.zero_apply]
  simpa only [ite_apply,Pi.zero_apply] using edge_reconstruction
    (fun j => rootedExtension n (fun i => SU2WilsonCoordinates.imaginary (A i)) (cellLink n x j))
    (fun j hj => rootedExtension_tree n _ _ ((cellLink_isTree n x j).mpr hj)) e


private theorem edge_field (n : Nat) (A : Tangent n) (v : Fin 16) (μ : Fin 4) (x : Site 4 n) :
    (WilsonConditionalCoercivity.edgeValue (packedField n A) (4*v.val+μ.val)) x=
      rootedExtension n (fun i => imaginary (A i)) (MaxwellAveragedBlock.cellPoint x (corner v),μ) := by
  have he : cellLink n x (⟨4*v.val+μ.val,by omega⟩ : Fin 64)=
      (MaxwellAveragedBlock.cellPoint x (corner v),μ) := by
    have hd : (4*v.val+μ.val)/4=v.val := by omega
    have hm : (4*v.val+μ.val)%4=μ.val := by omega
    unfold cellLink
    simp only [Fin.val_mk,hd,hm]
  simpa only [he] using packed_edgeValue n A (⟨4*v.val+μ.val,by omega⟩ : Fin 64) x

private theorem conjugate_one (a : ℍ) : adjointQuaternion (1:SU2) a=a := by
  change quaternion (1:SU2)*a*star (quaternion (1:SU2))=a
  simp only [quaternion_one,star_one,one_mul,mul_one]

private theorem neighbour_apply (n : Nat) (V : Link 4 n → SU2) (μ : Fin 4)
    (b : Space n) (x : Site 4 n) :
    (neighbour n V μ b) x=adjointQuaternion (V (x,μ)) (b (x+step μ)) := rfl

private theorem shifted_edge (n : Nat) (V : Link 4 n → SU2) (A : Tangent n)
    (v : Fin 16) (μ ν : Fin 4) (x : Site 4 n) :
    (if cellBit v.val μ.val=0 then
        WilsonConditionalCoercivity.edgeValue (packedField n A) (4*(flipCorner v μ).val+ν.val)
      else neighbour n V μ
        (WilsonConditionalCoercivity.edgeValue (packedField n A) (4*(flipCorner v μ).val+ν.val))) x=
      adjointQuaternion (referenceLift V (MaxwellAveragedBlock.cellPoint x (corner v),μ))
        (rootedExtension n (fun i => imaginary (A i))
          (MaxwellAveragedBlock.cellPoint x (corner v)+step μ,ν)) := by
  by_cases hb : cellBit v.val μ.val=0
  · rw [ite_eq_left hb,edge_field,referenceLift_cellPoint,ite_eq_left hb,
      cellPoint_add_step,ite_eq_left hb]
    rw [conjugate_one]
  · rw [ite_eq_right hb,referenceLift_cellPoint,ite_eq_right hb,
      cellPoint_add_step,ite_eq_right hb]
    rw [neighbour_apply,edge_field]

attribute [local irreducible] packedField neighbour WilsonConditionalCoercivity.edgeValue in
private theorem packed_curl (n : Nat) (V : Link 4 n → SU2) (A : Tangent n)
    (r : Fin 96) (x : Site 4 n) :
    (WilsonConditionalCoercivity.cellCurl (neighbour n V) (packedField n A) r) x=
      covariantCurl n V A (cellPlaquette n x r) := by
  let p : Fin 6 := ⟨r.val/16,by omega⟩
  let v : Fin 16 := ⟨r.val%16,Nat.mod_lt _ (by decide)⟩
  let μ : Fin 4 := (cellPlane p).val.1
  let ν : Fin 4 := (cellPlane p).val.2
  change
    (WilsonConditionalCoercivity.edgeValue (packedField n A) (4*v.val+μ.val)) x-
      (if cellBit v.val ν.val=0 then
        WilsonConditionalCoercivity.edgeValue (packedField n A) (4*(flipCorner v ν).val+μ.val)
      else neighbour n V ν
        (WilsonConditionalCoercivity.edgeValue (packedField n A) (4*(flipCorner v ν).val+μ.val))) x+
      (if cellBit v.val μ.val=0 then
        WilsonConditionalCoercivity.edgeValue (packedField n A) (4*(flipCorner v μ).val+ν.val)
      else neighbour n V μ
        (WilsonConditionalCoercivity.edgeValue (packedField n A) (4*(flipCorner v μ).val+ν.val))) x-
      (WilsonConditionalCoercivity.edgeValue (packedField n A) (4*v.val+ν.val)) x=_
  rw [edge_field,edge_field,shifted_edge,shifted_edge]
  change
    rootedExtension n (fun j => imaginary (A j)) (MaxwellAveragedBlock.cellPoint x (corner v),μ)-
      adjointQuaternion (referenceLift V (MaxwellAveragedBlock.cellPoint x (corner v),ν))
        (rootedExtension n (fun j => imaginary (A j)) (MaxwellAveragedBlock.cellPoint x (corner v)+step ν,μ))+
      adjointQuaternion (referenceLift V (MaxwellAveragedBlock.cellPoint x (corner v),μ))
        (rootedExtension n (fun j => imaginary (A j)) (MaxwellAveragedBlock.cellPoint x (corner v)+step μ,ν))-
      rootedExtension n (fun j => imaginary (A j)) (MaxwellAveragedBlock.cellPoint x (corner v),ν)=
    rootedExtension n (fun j => imaginary (A j)) (MaxwellAveragedBlock.cellPoint x (corner v),μ)+
      adjointQuaternion (referenceLift V (MaxwellAveragedBlock.cellPoint x (corner v),μ))
        (rootedExtension n (fun j => imaginary (A j)) (MaxwellAveragedBlock.cellPoint x (corner v)+step μ,ν))-
      adjointQuaternion (referenceLift V (MaxwellAveragedBlock.cellPoint x (corner v),ν))
        (rootedExtension n (fun j => imaginary (A j)) (MaxwellAveragedBlock.cellPoint x (corner v)+step ν,μ))-
      rootedExtension n (fun j => imaginary (A j)) (MaxwellAveragedBlock.cellPoint x (corner v),ν)
  abel

private def rowEquiv : Fin 96 ≃ Plane 4 × MaxwellAveragedBlock.Cell 4 :=
  (finProdFinEquiv : Fin 6 × Fin 16 ≃ Fin 96).symm.trans
    (Equiv.prodCongr cellPlaneEquiv cornerEquiv)

private theorem rowEquiv_apply (r : Fin 96) : rowEquiv r=
    (cellPlane ⟨r.val/16,by omega⟩,corner ⟨r.val%16,Nat.mod_lt _ (by decide)⟩) := rfl

private theorem sum_cellPlaquettes {E : Type*} [AddCommMonoid E] (n : Nat)
    (f : Plaquette 4 (doubleIndex n) → E) :
    (∑ x : Site 4 n,∑ r : Fin 96,f (cellPlaquette n x r))=∑ p,f p := by
  calc
    _=∑ x : Site 4 n,∑ p : Plane 4,∑ ε : MaxwellAveragedBlock.Cell 4,
        f (MaxwellAveragedBlock.cellPoint x ε,p) := by
      apply Finset.sum_congr rfl
      intro x _
      have h := rowEquiv.sum_comp (fun z => f (MaxwellAveragedBlock.cellPoint x z.2,z.1))
      simpa only [rowEquiv_apply,cellPlaquette,Fintype.sum_prod_type] using h
    _=∑ p : Plane 4,∑ z : Site 4 (doubleIndex n),f (z,p) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      exact MaxwellAveragedBlock.sum_cells (fun z => f (z,p))
    _=∑ p : Plaquette 4 (doubleIndex n),f p := by
      rw [Finset.sum_comm]
      simp only [Fintype.sum_prod_type]

private theorem packed_curl_mass (n : Nat) (V : Link 4 n → SU2) (A : Tangent n) :
    (∑ r : Fin 96,‖WilsonConditionalCoercivity.cellCurl (neighbour n V) (packedField n A) r‖^2)=
      ∑ p,‖covariantCurl n V A p‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2,packed_curl]
  rw [Finset.sum_comm]
  exact sum_cellPlaquettes n (fun p => ‖covariantCurl n V A p‖^2)


private theorem pair_tangent_product (a b : ℍ) (q r : SU2) :
    (a*quaternion q)*quaternion r+quaternion q*(b*quaternion r)=
      (a+adjointQuaternion q b)*(quaternion q*quaternion r) := by
  have hc : star (quaternion q)*quaternion q=1 := by
    rw [Quaternion.star_mul_self,normSq_quaternion]
    simp
  change _=(a+quaternion q*b*star (quaternion q))*(quaternion q*quaternion r)
  simp only [add_mul,mul_assoc]
  rw [←mul_assoc (star (quaternion q)) (quaternion q) (quaternion r),hc,one_mul]

private def pathTangent (n : Nat) (V : Link 4 n → SU2) (A : Tangent n)
    (l : Link 4 n) (ε : PathIndex) : ℍ :=
  let a := rootedExtension n (fun i => imaginary (A i))
  let z := MaxwellAveragedBlock.cellPoint l.1 ε
  a (z,l.2)+adjointQuaternion (referenceLift V (z,l.2)) (a (z+step l.2,l.2))

private def meanTangent (n : Nat) (V : Link 4 n → SU2) (A : Tangent n) (l : Link 4 n) : ℍ :=
  (1/16:ℝ) • ∑ ε : PathIndex,pathTangent n V A l ε

private theorem hasDerivAt_rooted_path (n : Nat) (V : Link 4 n → SU2) (A : Tangent n)
    (l : Link 4 n) (ε : PathIndex) :
    HasDerivAt (fun t : ℝ => quaternion (path (rootedChart n V (t • A)) l ε))
      (pathTangent n V A l ε*quaternion (V l)) 0 := by
  let z := MaxwellAveragedBlock.cellPoint l.1 ε
  have h := (hasDerivAt_rootedChart n V A (z,l.2)).mul
    (hasDerivAt_rootedChart n V A (z+step l.2,l.2))
  simp only [zero_smul,rootedChart_zero] at h
  have he : quaternion (referenceLift V (z,l.2))*quaternion (referenceLift V (z+step l.2,l.2))=
      quaternion (V l) := by
    rw [←quaternion_mul,referenceLift_pair V l.1 ε l.2]
  rw [pair_tangent_product,he] at h
  convert! h using 1
  funext t
  rw [path_eq_gaugeFix_pair,gaugeFix_rootedChart,quaternion_mul]
  rfl

private theorem hasDerivAt_rooted_mean (n : Nat) (V : Link 4 n → SU2) (A : Tangent n)
    (l : Link 4 n) :
    HasDerivAt (fun t : ℝ => mean (rootedChart n V (t • A)) l)
      (meanTangent n V A l*quaternion (V l)) 0 := by
  have h := (HasDerivAt.fun_sum (u:=univ) (fun ε _ => hasDerivAt_rooted_path n V A l ε)).const_smul (1/16:ℝ)
  convert! h using 1 <;> simp only [mean,meanTangent,smul_mul_assoc,Finset.sum_mul]


section AverageIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def pathAverage (U : Fin 4 → E →ₗᵢ[ℝ] E) (a : Fin 49 → E) (μ : Fin 4) : E :=
  (1/16:ℝ) • ∑ v : Fin 16,
    (WilsonConditionalCoercivity.edgeValue a (4*v.val+μ.val)+
    (if cellBit v.val μ.val=0 then
      WilsonConditionalCoercivity.edgeValue a (4*(flipCorner v μ).val+μ.val)
    else U μ (WilsonConditionalCoercivity.edgeValue a (4*(flipCorner v μ).val+μ.val))))

private theorem path_term (U : Fin 4 → E →ₗᵢ[ℝ] E) (a : Fin 49 → E) (μ : Fin 4) (v : Fin 16) :
    WilsonConditionalCoercivity.edgeValue a (4*v.val+μ.val)+
      (if cellBit v.val μ.val=0 then
        WilsonConditionalCoercivity.edgeValue a (4*(flipCorner v μ).val+μ.val)
      else U μ (WilsonConditionalCoercivity.edgeValue a (4*(flipCorner v μ).val+μ.val)))=
    ∑ i : Fin 49,
      (((if freeEdge i.val=4*v.val+μ.val then (1:ℝ) else 0)+
        (if cellBit v.val μ.val=0 ∧ freeEdge i.val=4*(flipCorner v μ).val+μ.val then 1 else 0)) • a i+
      (if ¬cellBit v.val μ.val=0 ∧ freeEdge i.val=4*(flipCorner v μ).val+μ.val then (1:ℝ) else 0) • U μ (a i)) := by
  by_cases hb : cellBit v.val μ.val=0
  · simp only [hb,ite_true,true_and,not_true_eq_false,false_and,ite_false,
      zero_smul,add_zero,add_smul,ite_smul,one_smul,
      WilsonConditionalCoercivity.edgeValue,Finset.sum_add_distrib]
  · simp only [hb,ite_false,false_and,not_false_eq_true,true_and,add_zero,
      ite_smul,one_smul,zero_smul,WilsonConditionalCoercivity.edgeValue,
      Finset.sum_add_distrib,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp only [map_zero]

private theorem own_sum (μ : Fin 4) (i : Fin 49) :
    (∑ v : Fin 16,
      ((if freeEdge i.val=4*v.val+μ.val then (1:ℝ) else 0)+
      (if cellBit v.val μ.val=0 ∧ freeEdge i.val=4*(flipCorner v μ).val+μ.val then 1 else 0)))=
    if freeEdge i.val%4=μ.val then if cellBit (freeEdge i.val/4) μ.val=0 then (1:ℝ) else 2 else 0 := by
  have h := ownCount_correct μ i
  unfold ownCount at h
  exact_mod_cast h

private theorem shifted_sum (μ : Fin 4) (i : Fin 49) :
    (∑ v : Fin 16,
      if ¬cellBit v.val μ.val=0 ∧ freeEdge i.val=4*(flipCorner v μ).val+μ.val then (1:ℝ) else 0)=
    if freeEdge i.val%4=μ.val ∧ cellBit (freeEdge i.val/4) μ.val=0 then (1:ℝ) else 0 := by
  have h := shiftedCount_correct μ i
  unfold shiftedCount at h
  exact_mod_cast h

private theorem pathAverage_eq_cellAverage (U : Fin 4 → E →ₗᵢ[ℝ] E) (a : Fin 49 → E) (μ : Fin 4) :
    pathAverage U a μ=WilsonConditionalCoercivity.cellAverage U a μ := by
  unfold pathAverage WilsonConditionalCoercivity.cellAverage
  simp_rw [path_term]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_add_distrib,←Finset.sum_smul,←Finset.sum_smul,own_sum,shifted_sum]
  split_ifs <;> simp_all <;> module


end AverageIdentity

private theorem packed_average (n : Nat) (V : Link 4 n → SU2) (A : Tangent n)
    (μ : Fin 4) (x : Site 4 n) :
    (WilsonConditionalCoercivity.cellAverage (neighbour n V) (packedField n A) μ) x=
      meanTangent n V A (x,μ) := by
  have hp (v : Fin 16) :
      (WilsonConditionalCoercivity.edgeValue (packedField n A) (4*v.val+μ.val)+
        (if cellBit v.val μ.val=0 then
          WilsonConditionalCoercivity.edgeValue (packedField n A) (4*(flipCorner v μ).val+μ.val)
        else neighbour n V μ
          (WilsonConditionalCoercivity.edgeValue (packedField n A) (4*(flipCorner v μ).val+μ.val)))) x=
      pathTangent n V A (x,μ) (corner v) := by
    change (WilsonConditionalCoercivity.edgeValue (packedField n A) (4*v.val+μ.val)) x+
      (if cellBit v.val μ.val=0 then
        WilsonConditionalCoercivity.edgeValue (packedField n A) (4*(flipCorner v μ).val+μ.val)
      else neighbour n V μ
        (WilsonConditionalCoercivity.edgeValue (packedField n A) (4*(flipCorner v μ).val+μ.val))) x=_
    rw [edge_field,shifted_edge]
    rfl
  rw [←pathAverage_eq_cellAverage]
  change (WithLp.ofLp ((1/16:ℝ) • ∑ v : Fin 16,
    (WilsonConditionalCoercivity.edgeValue (packedField n A) (4*v.val+μ.val)+
      (if cellBit v.val μ.val=0 then
        WilsonConditionalCoercivity.edgeValue (packedField n A) (4*(flipCorner v μ).val+μ.val)
      else neighbour n V μ
        (WilsonConditionalCoercivity.edgeValue (packedField n A) (4*(flipCorner v μ).val+μ.val)))))) x=_
  rw [WithLp.ofLp_smul,WithLp.ofLp_sum]
  change (1/16:ℝ) • (∑ v : Fin 16,
    (WilsonConditionalCoercivity.edgeValue (packedField n A) (4*v.val+μ.val)+
      (if cellBit v.val μ.val=0 then
        WilsonConditionalCoercivity.edgeValue (packedField n A) (4*(flipCorner v μ).val+μ.val)
      else neighbour n V μ
        (WilsonConditionalCoercivity.edgeValue (packedField n A) (4*(flipCorner v μ).val+μ.val)))) x)=_
  simp_rw [hp]
  unfold meanTangent
  refine congrArg (fun q : ℍ => (1/16:ℝ) • q) ?_
  exact cornerEquiv.sum_comp (fun ε => pathTangent n V A (x,μ) ε)

private theorem packed_average_mass (n : Nat) (V : Link 4 n → SU2) (A : Tangent n) :
    (∑ μ : Fin 4,‖WilsonConditionalCoercivity.cellAverage (neighbour n V) (packedField n A) μ‖^2)=
      ∑ l : Link 4 n,‖meanTangent n V A l‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2,packed_average]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type]


private theorem rho_centered (s : ℝ) (v : SU2) (m : ℍ) :
    rho s (quaternion v⁻¹*m) 1=rho s m v := by
  have hf : frame v⁻¹ 1 m=quaternion v⁻¹*m := by
    change (quaternion v⁻¹*m)*quaternion ((1:SU2)⁻¹)=_
    simp only [inv_one,quaternion_one,mul_one]
  have h := rho_frame s v⁻¹ 1 v m
  rw [hf] at h
  simpa only [inv_mul_cancel,inv_one,mul_one] using h

private theorem actual_kernel_second_lower (n : Nat) (V : Link 4 n → SU2) (A : Tangent n)
    (l : Link 4 n) {s : ℝ} (hs : 0≤s) :
    s*‖meanTangent n V A l‖^2≤
      deriv (deriv (fun t : ℝ => -Real.log (rho s (mean (rootedChart n V (t • A)) l) (V l)))) 0 := by
  let U (t : ℝ) := rootedChart n V (t • A)
  let P (ε : PathIndex) (t : ℝ) := quaternion ((V l)⁻¹*path (U t) l ε)
  have hP (ε : PathIndex) : ContDiff ℝ 2 (P ε) := by
    have hp := contDiff_path U (fun e => (WilsonConditionalKinetic.rootedRay_jet n V A e).left.smooth) l ε
    simpa only [P,quaternion_mul] using contDiff_const.mul hp
  have hp0 (ε : PathIndex) : P ε 0=1 := by
    simp only [P,U,zero_smul,rootedChart_zero,path_eq_gaugeFix_pair,
      gaugeFix_referenceLift,referenceLift_pair,inv_mul_cancel,quaternion_one]
  have hm (t : ℝ) : meanCurve P t=quaternion ((V l)⁻¹)*mean (U t) l := by
    simp only [meanCurve,P,mean,quaternion_mul,←Finset.mul_sum,←mul_smul_comm]
  have he : (fun t => -Real.log (rho s (meanCurve P t) 1))=
      (fun t => -Real.log (rho s (mean (U t) l) (V l))) := by
    funext t
    rw [hm,rho_centered]
  have hd := (hasDerivAt_rooted_mean n V A l).const_mul (quaternion ((V l)⁻¹))
  have hnorm : ‖deriv (meanCurve P) 0‖^2=‖meanTangent n V A l‖^2 := by
    rw [show meanCurve P=(fun t => quaternion ((V l)⁻¹)*mean (U t) l) from funext hm]
    rw [hd.deriv,norm_mul,norm_mul,norm_quaternion,norm_quaternion,one_mul,mul_one]
  have hk := mean_kernel_hessian P hP (fun ε t => norm_quaternion _) hp0
    (fun _ => (1:SU2)) (by simpa only [quaternion_one] using (contDiff_const (c:=(1:ℍ)))) rfl s
  simp only [quaternion_one,deriv_const',deriv_const,zero_sub,norm_neg] at hk
  rw [he] at hk
  have hv := variance_nonneg (fun ε => deriv (P ε) 0)
  rw [←deriv_meanCurve P (fun ε => (hP ε).differentiable (by norm_num)) 0] at hv
  have hc : 0≤s*(1-radialMean s 1) := mul_nonneg hs (sub_nonneg.mpr (radialMean_le_one s 1))
  rw [←hnorm,hk.deriv]
  exact le_add_of_nonneg_right (mul_nonneg hc hv)


/-- The positive Wilson reserve with the complete relative normalized kernel cost. -/
def reserveHamiltonian (n : Nat) (β α : ℝ) (V : Link 4 n → SU2)
    (U : Link 4 (doubleIndex n) → SU2) : ℝ :=
  β*wilsonReserve*SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U+
    ∑ l : Link 4 n,relativeKernelCost (α*β) (mean U l) (V l)

private theorem contDiff_reserveHamiltonian (n : Nat) (β α : ℝ) (V : Link 4 n → SU2) :
    ContDiff ℝ 2 (fun B : Tangent n => reserveHamiltonian n β α V (rootedChart n V B)) := by
  unfold reserveHamiltonian
  apply ContDiff.add
  · exact contDiff_const.mul ((contDiff_action_rootedChart n V).of_le (by simp))
  · apply ContDiff.sum
    intro l _
    exact SU2WilsonAveragedStein.contDiff_relativeKernelCost (α*β) _ _
      ((contDiff_mean_rootedChart n V l).of_le (by simp)) contDiff_const

/-- The reserve comparison at the actual rooted reference, before a Haar chart correction. -/
theorem reserveHamiltonian_hessian_lower (n : Nat) {β α θ : ℝ} (hβ : 0≤β) (hα : 4≤α)
    (hθ : 0≤θ) (V : Link 4 n → SU2)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤θ)
    (A : Tangent n) :
    β*(uniformConditionalRate 4-312*wilsonReserve*θ)*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ => reserveHamiltonian n β α V (rootedChart n V (t • A)))) 0 := by
  let W (t : ℝ) := SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) (rootedChart n V (t • A))
  let K (l : Link 4 n) (t : ℝ) := relativeKernelCost (α*β) (mean (rootedChart n V (t • A)) l) (V l)
  have hs : 0≤α*β := mul_nonneg (by linarith only [hα]) hβ
  have hW : ContDiff ℝ 2 W :=
    ((contDiff_action_rootedChart n V).of_le (by simp)).comp (contDiff_id.smul_const A)
  have hK (l : Link 4 n) : ContDiff ℝ 2 (K l) :=
    SU2WilsonAveragedStein.contDiff_relativeKernelCost (α*β) _ _
      (((contDiff_mean_rootedChart n V l).of_le (by simp)).comp (contDiff_id.smul_const A)) contDiff_const
  let f : Option (Link 4 n) → ℝ → ℝ := fun o =>
    match o with
    | none => fun t => (β*wilsonReserve)*W t
    | some l => K l
  have hf (o : Option (Link 4 n)) : ContDiffAt ℝ 2 (f o) 0 := by
    cases o with
    | none => exact (contDiff_const.mul hW).contDiffAt
    | some l => exact (hK l).contDiffAt
  have he : (fun t : ℝ => reserveHamiltonian n β α V (rootedChart n V (t • A)))=
      (fun t => ∑ o,f o t) := by
    funext t
    simp only [Fintype.sum_option,f,reserveHamiltonian,W,K]
  rw [he,deriv2_sum f hf]
  simp only [Fintype.sum_option,f,deriv2_const_mul]
  have hw := actual_wilson_hessian_lower n V A hθ hV
  have hws := mul_le_mul_of_nonneg_left hw (mul_nonneg hβ wilsonReserve_pos.le)
  have hk (l : Link 4 n) :
      (α*β)*‖meanTangent n V A l‖^2≤deriv (deriv (K l)) 0 := by
    simpa only [K,relativeKernelCost,deriv_add_const'] using actual_kernel_second_lower n V A l hs
  have hks := Finset.sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n))) => hk l)
  rw [←Finset.mul_sum] at hks
  have hg : uniformConditionalRate 4*SU2HaarLaplace.coordinateMass A≤
      wilsonReserve*(∑ p,‖covariantCurl n V A p‖^2)+α*(∑ l : Link 4 n,‖meanTangent n V A l‖^2) := by
    simpa only [sub_zero,one_mul,packed_curl_mass,packed_average_mass] using
      global_cell_bound n V A (α:=α) (t:=0) hα (by norm_num)
  have hgs := mul_le_mul_of_nonneg_left hg hβ
  change β*(uniformConditionalRate 4-312*wilsonReserve*θ)*SU2HaarLaplace.coordinateMass A≤
    (β*wilsonReserve)*deriv (deriv W) 0+∑ l,deriv (deriv (K l)) 0
  nlinarith only [hws,hks,hgs]

/-- The same stated action with its exact independent-root Haar chart cost. -/
def reserveLogHamiltonian (n : Nat) (β α : ℝ) (V : Link 4 n → SU2) (B : Tangent n) : ℝ :=
  reserveHamiltonian n β α V (rootedChart n V B)+∑ i,haarPotential (B i)

/-- The actual rooted-reference comparison including the full Haar chart cost. -/
theorem reserveLogHamiltonian_hessian_lower (n : Nat) {β α θ : ℝ} (hβ : 0≤β) (hα : 4≤α)
    (hθ : 0≤θ) (V : Link 4 n → SU2)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤θ)
    (A : Tangent n) :
    (β*(uniformConditionalRate 4-312*wilsonReserve*θ)-64*Real.exp 2)*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ => reserveLogHamiltonian n β α V (t • A))) 0 := by
  let f : Option (RootIndex n) → ℝ → ℝ := fun o => match o with
    | none => fun t => reserveHamiltonian n β α V (rootedChart n V (t • A))
    | some i => fun t => haarPotential (t • A i)
  have hf (o : Option (RootIndex n)) : ContDiffAt ℝ 2 (f o) 0 := by
    cases o with
    | none => exact ((contDiff_reserveHamiltonian n β α V).comp (contDiff_id.smul_const A)).contDiffAt
    | some i => simpa only [zero_add] using
        haarPotential_ray_regular (B:=(0:Vector)) (by norm_num) (A i)
  have he : (fun t : ℝ => reserveLogHamiltonian n β α V (t • A))=(fun t => ∑ o,f o t) := by
    funext t
    simp only [reserveLogHamiltonian,Fintype.sum_option,f,Pi.smul_apply]
  rw [he,deriv2_sum f hf]
  simp only [Fintype.sum_option,f]
  have hh (i : RootIndex n) :
      -(64*Real.exp 2)*‖A i‖^2≤deriv (deriv (fun t : ℝ => haarPotential (t • A i))) 0 := by
    have h := (abs_le.mp (haarPotential_ray_second_bound (B:=(0:Vector)) (by norm_num) (A i))).1
    simpa only [zero_add,neg_mul] using h
  have hhs := Finset.sum_le_sum (fun i (_ : i∈(univ : Finset (RootIndex n))) => hh i)
  rw [←Finset.mul_sum] at hhs
  change -(64*Real.exp 2)*SU2HaarLaplace.coordinateMass A≤_ at hhs
  have hb := reserveHamiltonian_hessian_lower n hβ hα hθ V hV A
  nlinarith only [hb,hhs]


/-- A positive counting-mass gap at zero, on explicit curvature and thermal thresholds. -/
theorem reserveLogHamiltonian_hessian_gap (n : Nat) {β α θ : ℝ} (hβ : 0≤β) (hα : 4≤α)
    (hθ : 0≤θ)
    (hcurv : θ≤uniformConditionalRate 4/(1248*wilsonReserve))
    (hlarge : 256*Real.exp 2/uniformConditionalRate 4≤β)
    (V : Link 4 n → SU2)
    (hV : ∀ p : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt p i)))-1‖≤θ)
    (A : Tangent n) :
    (β*uniformConditionalRate 4/2)*SU2HaarLaplace.coordinateMass A≤
      deriv (deriv (fun t : ℝ => reserveLogHamiltonian n β α V (t • A))) 0 := by
  have hg : 0<uniformConditionalRate 4 := uniformConditionalRate_pos (by norm_num)
  have hc : 312*wilsonReserve*θ≤uniformConditionalRate 4/4 := by
    have h := (le_div_iff₀ (by positivity [wilsonReserve_pos] : 0<(1248:ℝ)*wilsonReserve)).mp hcurv
    nlinarith only [h]
  have hh : 64*Real.exp 2≤β*uniformConditionalRate 4/4 := by
    have h := (div_le_iff₀ hg).mp hlarge
    linarith only [h]
  have hcoef : β*uniformConditionalRate 4/2≤
      β*(uniformConditionalRate 4-312*wilsonReserve*θ)-64*Real.exp 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hc hβ,hh]
  have hm : 0≤SU2HaarLaplace.coordinateMass A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  exact (mul_le_mul_of_nonneg_right hcoef hm).trans
    (reserveLogHamiltonian_hessian_lower n hβ hα hθ V hV A)


end Mettapedia.QuantumTheory.YangMills.WilsonConditionalReserve
