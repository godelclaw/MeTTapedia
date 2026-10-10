import Mettapedia.GraphTheory.FourColor.RefinedBeltTerminalPorts

/-!
# The two original caps outside a complete refined belt

The original facial traversal observes every A and B vertex in each belt
row. Rectangular coordinates are injective and have exactly the tube's
vertex cardinality. Thus the embedding contains the whole belt and no
additional vertices. Its retained exterior consists precisely of the two
polar caps, with the original darts and edge mates unchanged.
-/

namespace Mettapedia.GraphTheory.FourColor.RefinedBeltExterior

open RefinedIcosahedralBelt RefinedIcosahedralRow RefinedIcosahedralSeam
open RefinedIcosahedralContinuation RefinedBeltTerminalPorts
open ZigzagRing GoertzelV24OpenTangleComposition TwoSidedOpenTangleData
open Fin.NatCast

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable tubeVertexFintype tubeInteriorFintype
variable {k : ℕ} [NeZero k]

/-- The same cursor reads the A side on entry to every original row. -/
theorem cursor_entry (r : ℕ) (hr : r < k) (i : Fin (5*k)) :
    (map k).alpha (cut.cursor r i) =
      dart (a ⟨r,hr⟩ (-i-(r : Fin (5*k)))) 2 := by
  cases r with
  | zero =>
    simpa [ThreeStepCutRow.Cut.cursor,RefinedIcosahedralRow.cut,a] using
      (congrArg (map k).alpha (order_dart i)).trans
        (cap_mate (column (-i)).1 (column (-i)).2)
  | succ r =>
    rw [cursor_row r (by omega)]
    change TriangularRefinement.flip coarse _ = _
    rw [row_rung _ _ _ (by simpa using hr)]

abbrev Coordinates (k : ℕ) := Fin 5 × Fin k × Fin k × Bool

abbrev CompleteSlab (k : ℕ) [NeZero k] :=
  TubeSlab.SlabOf (map k) (tube (5*k) (k-1)).data north

section Embedded
variable (S : CompleteSlab k) (rotation : S.RotationCompatible)
  (input : ∀ i, (map k).alpha (S.ι (.inr (.inl i))) = (cut.order i).1.1)
include rotation input

private theorem output_readback
    (R : CorridorTrace (5*k) (tube (5*k) (k-1)).data (k-1))
    (r : ℕ) (hr : r ≤ k-1) (i : Fin (5*k)) :
    S.ι (R.output r i) = cut.cursor (r+1) i := by
  have h := source_output R S rotation r hr i
  rw [input i] at h
  exact h

private theorem entry_readback
    (R : CorridorTrace (5*k) (tube (5*k) (k-1)).data (k-1))
    (r : ℕ) (hr : r ≤ k-1) (i : Fin (5*k)) :
    S.ι (R.entry r i) = (map k).alpha (cut.cursor r i) := by
  cases r with
  | zero =>
    rw [R.first]
    have h := congrArg (map k).alpha (input i)
    rw [(map k).alpha_involutive] at h
    exact h
  | succ r =>
    obtain ⟨H,p,output⟩ := R.hexagonal r (by omega) i
    have matched := R.matched r (by omega) i
    rw [output] at matched
    change Sum.inl ((tube (5*k) (k-1)).data.interiorAlpha (H.dart p)) =
      R.entry (r+1) i at matched
    rw [←matched,←S.alpha_interior,←output,output_readback S rotation input R r (by omega)]

/-- Every original A triangle belongs to the recognized tube. -/
theorem rowA_image (r : Fin k) (c : Fin (5*k)) :
    ∃ u, S.vtx u = a r c := by
  obtain ⟨R,_⟩ := tube_trace_terminal (5*k) (k-1)
  let i := -c-(r.val : Fin (5*k))
  have col : -i-(r.val : Fin (5*k)) = c := by dsimp [i]; abel
  have h := entry_readback S rotation input R r.val (by have := r.isLt; omega) i
  rw [cursor_entry r.val r.isLt i,col] at h
  refine ⟨(tube (5*k) (k-1)).data.vertOf (R.entry r.val i),?_⟩
  exact (S.vert_ι _).symm.trans (congrArg (map k).vertOf h)

/-- Every original B triangle belongs to the same recognized tube. -/
theorem rowB_image (r : Fin k) (c : Fin (5*k)) :
    ∃ u, S.vtx u = b r c := by
  obtain ⟨R,_⟩ := tube_trace_terminal (5*k) (k-1)
  let i := -c-((r.val+1 : ℕ) : Fin (5*k))
  have col : -i-((r.val+1 : ℕ) : Fin (5*k)) = c := by dsimp [i]; abel
  have h := output_readback S rotation input R r.val (by have := r.isLt; omega) i
  rw [cursor_row r.val r.isLt i,col] at h
  refine ⟨(tube (5*k) (k-1)).data.vertOf (R.output r.val i),?_⟩
  exact (S.vert_ι _).symm.trans (congrArg (map k).vertOf h)

private theorem coordinate_image (z : Coordinates k) :
    ∃ u, S.vtx u = rowVertex z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  rcases z with ⟨i,r,s,q⟩
  cases q
  · simpa only [rowVertex,Bool.false_eq_true,ite_false,a,Equiv.apply_symm_apply]
      using rowA_image S rotation input r (column.symm (i,s))
  · simpa only [rowVertex,ite_true,b,Equiv.apply_symm_apply]
      using rowB_image S rotation input r (column.symm (i,s))

private def selected (z : Coordinates k) : (tube (5*k) (k-1)).V :=
  Classical.choose (coordinate_image S rotation input z)

private theorem selected_readback (z : Coordinates k) :
    S.vtx (selected S rotation input z) = rowVertex z.1 z.2.1 z.2.2.1 z.2.2.2 :=
  Classical.choose_spec (coordinate_image S rotation input z)

private theorem selected_injective : Function.Injective (selected S rotation input) := by
  intro z t same
  apply rowVertex_injective
  exact (selected_readback S rotation input z).symm.trans
    ((congrArg S.vtx same).trans (selected_readback S rotation input t))

omit rotation input in
private theorem coordinate_card :
    Fintype.card (Coordinates k) = Fintype.card (tube (5*k) (k-1)).V := by
  have counted : Fintype.card (tube (5*k) (k-1)).V = 2*(5*k)*(k-1+1) := by
    simpa only [Nat.card_eq_fintype_card] using tube_vertex_card (5*k) (k-1)
  rw [counted]
  simp only [Coordinates,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  have height : k-1+1 = k := by have := NeZero.pos k; omega
  rw [height]
  ring

omit rotation input [NeZero k] in
private theorem row_belt (z : Coordinates k) :
    (rowVertex z.1 z.2.1 z.2.2.1 z.2.2.2).1.2 = 1 ∨
      (rowVertex z.1 z.2.1 z.2.2.1 z.2.2.2).1.2 = 2 := by
  rcases z with ⟨i,r,s,q⟩
  cases q <;> simp only [rowVertex,Bool.false_eq_true,ite_false,ite_true]
  · unfold rowA; split_ifs <;> simp
  · unfold rowB; split_ifs <;> simp

/-- The actual embedded vertices are exactly the two original belt layers.
The cardinality argument excludes additional cap vertices. -/
theorem image_iff (v : FineVertex k) :
    (∃ u, S.vtx u = v) ↔ v.1.2 = 1 ∨ v.1.2 = 2 := by
  constructor
  · rintro ⟨u,rfl⟩
    have onto : Function.Surjective (selected S rotation input) :=
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨selected_injective S rotation input,coordinate_card⟩).2
    obtain ⟨z,hz⟩ := onto u
    rw [←hz,selected_readback S rotation input z]
    exact row_belt z
  · intro belt
    obtain ⟨u,hu⟩ := coordinate_image S rotation input (decode v)
    exact ⟨u,hu.trans (row_decode v belt)⟩

/-- The retained exterior is precisely the original north and south caps. -/
theorem outsideKeep_iff (v : FineVertex k) :
    S.outsideKeep v ↔ v.1.2 = 0 ∨ v.1.2 = 3 := by
  have image : (∃ u, v = S.vtx u) ↔ v.1.2 = 1 ∨ v.1.2 = 2 := by
    simpa only [eq_comm] using image_iff S rotation input v
  change ¬ (∃ u, v = S.vtx u) ↔ _
  rw [image]
  rcases v with ⟨⟨i,layer⟩,t⟩
  fin_cases layer <;> simp

end Embedded

/-- Geometric recognition supplies the complete belt and the exact retained
cap classification without a colouring or a supplied exterior witness. -/
theorem supplied_caps (short : ShortFaces (k := k)) :
    ∃ S : CompleteSlab k, S.RotationCompatible ∧
      (∀ i, (map k).alpha (S.ι (.inr (.inl i))) = (cut.order i).1.1) ∧
      ∀ v, S.outsideKeep v ↔ v.1.2 = 0 ∨ v.1.2 = 3 := by
  obtain ⟨S,rotation,input⟩ := literal_belt short
  exact ⟨S,rotation,input,outsideKeep_iff S rotation input⟩

end
end Mettapedia.GraphTheory.FourColor.RefinedBeltExterior
