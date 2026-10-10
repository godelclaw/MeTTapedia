import Mettapedia.GraphTheory.FourColor.RefinedIcosahedralBelt
import Mettapedia.GraphTheory.FourColor.ThreeStepCutRow

/-!
# The polar-cap boundary independently supplies a refined belt row

The boundary is computed from the literal cell constructor. Its entire
ordered cut and three-step facial return are proved from fine edge mates.
The existing geometric recognizer consumes those observations. No row
occurrence or successful colouring is provided as an input.
-/

namespace Mettapedia.GraphTheory.FourColor.RefinedIcosahedralRow

open RefinedIcosahedralBelt
open GoertzelV24RotationCutDartDecomposition

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : ℕ} [NeZero k]

def north (v : FineVertex k) : Prop := v.1.2 = 0

def capDart (i : Fin 5) (s : Fin k) : FineDart k :=
  ((i,0),TriangularCellSubdivision.boundaryDart 1 s)

theorem cap_mate (i : Fin 5) (s : Fin k) :
    (map k).alpha (capDart i s) = dart (rowA i 0 s) 2 := by
  change TriangularRefinement.flip coarse
    ((i,0),TriangularCellSubdivision.boundaryDart 1 s) = _
  rw [TriangularRefinement.flip_boundary]
  simp [coarse,coarseFlip,TriangularCellSubdivision.boundaryDart,
    rowA,dart,Cell.up]

def boundary (c : Fin 5 × Fin k) : BoundaryDart (map k) north :=
  ⟨⟨capDart c.1 c.2,rfl⟩,by
    rw [cap_mate]
    change ¬north (rowA c.1 0 c.2)
    simp [north,rowA]⟩

theorem boundary_injective : Function.Injective (boundary (k := k)) := by
  intro c d same
  have hc := congrArg (fun b : BoundaryDart (map k) north => b.1.1.1.1) same
  have ht := congrArg (fun b : BoundaryDart (map k) north =>
    TriangularCellSubdivision.segment b.1.1.2) same
  apply Prod.ext
  · exact hc
  · change TriangularCellSubdivision.segment (TriangularCellSubdivision.boundaryDart 1 c.2) =
      TriangularCellSubdivision.segment (TriangularCellSubdivision.boundaryDart 1 d.2) at ht
    simpa only [TriangularCellSubdivision.segment_boundaryDart] using ht

theorem boundary_surjective : Function.Surjective (boundary (k := k)) := by
  rintro ⟨⟨⟨⟨i,layer⟩,t,s⟩,hn⟩,hout⟩
  change layer = 0 at hn
  subst layer
  have hb : TriangularCellSubdivision.Boundary (t,s) := by
    by_contra h
    apply hout
    change north ((TriangularRefinement.flip coarse ((i,0),(t,s))).1,
      (TriangularRefinement.flip coarse ((i,0),(t,s))).2.1)
    rw [TriangularRefinement.flip_interior _ _ _ h]
    rfl
  have hs : s = 1 := by
    by_contra h
    apply hout
    change north ((TriangularRefinement.flip coarse ((i,0),(t,s))).1,
      (TriangularRefinement.flip coarse ((i,0),(t,s))).2.1)
    rw [← TriangularCellSubdivision.boundaryDart_segment (t,s) hb,
      TriangularRefinement.flip_boundary]
    fin_cases s <;> simp_all [north,coarse,coarseFlip]
  refine ⟨(i,TriangularCellSubdivision.segment (t,s)),?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change ((i,0),TriangularCellSubdivision.boundaryDart 1
    (TriangularCellSubdivision.segment (t,s))) = ((i,0),(t,s))
  rw [← hs,TriangularCellSubdivision.boundaryDart_segment (t,s) hb]

def boundaryEquiv : Fin 5 × Fin k ≃ BoundaryDart (map k) north :=
  Equiv.ofBijective boundary ⟨boundary_injective,boundary_surjective⟩

def negative : Equiv.Perm (Fin (5*k)) where
  toFun c := -c
  invFun c := -c
  left_inv _ := neg_neg _
  right_inv _ := neg_neg _

def order : Fin (5*k) ≃ BoundaryDart (map k) north :=
  (negative.trans column).trans boundaryEquiv

theorem order_dart (i : Fin (5*k)) :
    (order i).1.1 = capDart (column (-i)).1 (column (-i)).2 := rfl

theorem row_left (r : Fin k) (c : Fin (5*k)) :
    (map k).alpha (dart (rowA (column c).1 r (column c).2) 0) =
      dart (rowB (column (c-1)).1 r (column (c-1)).2)
        (nextSide r (column (c-1)).2) := by
  change TriangularRefinement.flip coarse _ = _
  have h := row_next (column (c-1)).1 r (column (c-1)).2
  rw [column_next] at h
  simp only [sub_add_cancel] at h
  have hh := congrArg (TriangularRefinement.flip coarse) h
  simpa only [TriangularRefinement.flip_involutive] using hh.symm

theorem row_pair_reverse (r : Fin k) (c : Fin (5*k)) :
    (map k).alpha (dart (rowB (column c).1 r (column c).2) (pairSide r (column c).2)) =
      dart (rowA (column c).1 r (column c).2) 1 := by
  change TriangularRefinement.flip coarse _ = _
  have h := congrArg (TriangularRefinement.flip coarse)
    (row_pair (column c).1 r (column c).2)
  simpa only [TriangularRefinement.flip_involutive] using h.symm

theorem cap_three_steps (c : Fin (5*k)) :
    ((map k).phi ^ 3) (capDart (column c).1 (column c).2) =
      dart (rowA (column (c-1)).1 0 (column (c-1)).2) 2 := by
  simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply]
  have first : (map k).phi (capDart (column c).1 (column c).2) =
      dart (rowA (column c).1 0 (column c).2) 0 := by
    rw [RotationSystem.phi_apply,cap_mate]
    rfl
  have second : (map k).phi (dart (rowA (column c).1 0 (column c).2) 0) =
      dart (rowB (column (c-1)).1 0 (column (c-1)).2)
        (pairSide 0 (column (c-1)).2) := by
    rw [RotationSystem.phi_apply,row_left]
    change dart (rowB (column (c-1)).1 0 (column (c-1)).2)
      (nextSide 0 (column (c-1)).2+1) = _
    rw [b_rotation_pair]
  rw [first,second,RotationSystem.phi_apply,row_pair_reverse]
  rfl

theorem order_simple : Function.Injective
    (fun i : Fin (5*k) => (map k).vertOf (order i).1.1) := by
  intro i j same
  change (map k).vertOf (order i).1.1 = (map k).vertOf (order j).1.1 at same
  rw [order_dart,order_dart] at same
  change (((column (-i)).1,0),(TriangularCellSubdivision.boundaryDart 1 (column (-i)).2).1) =
    (((column (-j)).1,0),(TriangularCellSubdivision.boundaryDart 1 (column (-j)).2).1) at same
  apply negative.injective
  change -i = -j
  apply column.injective
  apply Prod.ext
  · have h := congrArg (fun v : FineVertex k => v.1.1) same
    exact h
  · have h := congrArg (fun v : FineVertex k => v.2.1.2.2) same
    simpa [TriangularCellSubdivision.boundaryDart,Cell.up] using h

/-- The existing recognizer's input is an output of the literal refinement. -/
def cut : ThreeStepCutRow.Cut (map k) (5*k) north where
  order := order
  simple := order_simple
  three_steps := by
    intro i
    rw [order_dart,cap_three_steps,order_dart,cap_mate]
    have he : -i-1 = -(i+1) := by simp [sub_eq_add_neg,add_comm]
    rw [he]

theorem cut_input (i : Fin (5*k)) :
    cut.input i = dart (rowA (column (-i)).1 0 (column (-i)).2) 2 := by
  change (map k).alpha (order i).1.1 = _
  rw [order_dart,cap_mate]

theorem cut_middle (i : Fin (5*k)) :
    cut.middle i = dart (rowB (column (-i-1)).1 0 (column (-i-1)).2)
      (nextSide 0 (column (-i-1)).2) := by
  change (map k).alpha ((map k).rho (cut.input i)) = _
  rw [cut_input]
  change (map k).alpha (dart (rowA (column (-i)).1 0 (column (-i)).2) 0) = _
  exact row_left 0 (-i)

theorem cut_vertex_A (i : Fin (5*k)) :
    cut.vertex (.inl i) = rowA (column (-i)).1 0 (column (-i)).2 := by
  change (map k).vertOf (cut.input i) = _
  rw [cut_input]
  rfl

theorem cut_vertex_B (i : Fin (5*k)) :
    cut.vertex (.inr i) = rowB (column (-i-1)).1 0 (column (-i-1)).2 := by
  change (map k).vertOf (cut.middle i) = _
  rw [cut_middle]
  rfl

theorem cut_output (i : Fin (5*k)) :
    cut.dart (.inr (.inr i)) =
      dart (rowB (column (-i-1)).1 0 (column (-i-1)).2)
        (outSide 0 (column (-i-1)).2) := by
  change ((map k).rho ^ 2) (cut.middle i) = _
  rw [cut_middle]
  simp only [pow_succ',pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply]
  change dart (rowB (column (-i-1)).1 0 (column (-i-1)).2)
    (nextSide 0 (column (-i-1)).2+1+1) = _
  rw [b_rotation_pair,b_rotation_output]

theorem output_mate (hk : 2 ≤ k) (i : Fin (5*k)) :
    (map k).alpha (cut.dart (.inr (.inr i))) =
      dart (rowA (column (-i-1)).1 ⟨1,by omega⟩ (column (-i-1)).2) 2 := by
  rw [cut_output]
  exact row_rung (column (-i-1)).1 0 (column (-i-1)).2 (by simp; omega)

theorem output_outside (hk : 2 ≤ k) (i : Fin (5*k)) :
    ¬north ((map k).vertOf ((map k).alpha (cut.dart (.inr (.inr i))))) := by
  rw [output_mate hk]
  change ¬north (rowA _ (⟨1,by omega⟩ : Fin k) _)
  unfold north rowA
  split_ifs <;> simp

theorem output_off_row (hk : 2 ≤ k) (i : Fin (5*k)) (v : ZigzagRing.Vtx (5*k)) :
    (map k).vertOf ((map k).alpha (cut.dart (.inr (.inr i)))) ≠ cut.vertex v := by
  rw [output_mate hk]
  change rowA _ (⟨1,by omega⟩ : Fin k) _ ≠ cut.vertex v
  intro same
  cases v with
  | inl j =>
    rw [cut_vertex_A] at same
    have bad := congrArg (fun v : FineVertex k => (decode v).2.1.val) same
    simp only [decode_rowA] at bad
    change 1 = 0 at bad
    omega
  | inr j =>
    rw [cut_vertex_B] at same
    have bad := congrArg (fun v : FineVertex k => (decode v).2.1.val) same
    simp only [decode_rowA,decode_rowB] at bad
    change 1 = 0 at bad
    omega

/-- Initial row recognition on every refined source with at least two
rows. All stars, incidences and exterior guards are constructed. -/
def row (hk : 2 ≤ k) : TubeSlab.ZigzagSlab (map k) (5*k) north where
  ι := cut.dart
  vtx := cut.vertex
  ι_inj := cut.dart_injective (TriangularRefinement.map_cubic3 coarse)
  vtx_inj := cut.vertex_injective (TriangularRefinement.map_cubic3 coarse)
  vtx_not_inner := cut.vertex_outside (TriangularRefinement.map_cubic3 coarse)
  vert_ι := cut.dart_vertex
  alpha_interior := cut.dart_alpha (TriangularRefinement.map_cubic3 coarse)
  in_inner := cut.input_mate_inside
  out_not_inner := output_outside hk
  out_not_slab := output_off_row hk
  cubic_slab := cut.dart_fiber (TriangularRefinement.map_cubic3 coarse)
  boundary_inner b := by
    obtain ⟨i,hi⟩ := order.surjective b
    refine ⟨i,?_⟩
    change b.1.1 = (map k).alpha (cut.input i)
    rw [ThreeStepCutRow.Cut.input,(map k).alpha_involutive]
    change b.1.1 = (order i).1.1
    exact (congrArg (fun b : BoundaryDart (map k) north => b.1.1) hi).symm

theorem row_rotation (hk : 2 ≤ k) : (row hk).RotationCompatible :=
  cut.dart_rotation (TriangularRefinement.map_cubic3 coarse)

end
end Mettapedia.GraphTheory.FourColor.RefinedIcosahedralRow
