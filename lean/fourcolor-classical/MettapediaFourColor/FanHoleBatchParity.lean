import MettapediaFourColor.FanHoleBatchOutput

/-!
# Native joint fan outputs before parity cancellation

Independent fan holes always produce one actual spherical triangulation.
The degree parity at every retained vertex is computed exactly, even when
it is not yet even. This permits partial parity transport to compose before
closing the final Eulerian colouring argument.
-/

namespace FourColor.FanHoleBatch

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere FanHoleSite

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

universe u v w z

variable {V : Type u} {E : Type v} {I : Type z}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{u, v, w} V E) (sites : I → Site R)
  [Fintype I] [DecidableEq I]

/-- A genuine native sphere, with exact retained vertices and descent. -/
structure ParityOutput where
  Vertex : Type u
  Edge : Type v
  [vertexFinite : Fintype Vertex]
  [vertexDecidable : DecidableEq Vertex]
  [edgeFinite : Fintype Edge]
  [edgeDecidable : DecidableEq Edge]
  rotation : RotationSystem.{u, v, w} Vertex Edge
  geometry : Geometry rotation
  retained : Vertex ≃ ↥(Kept sites)
  preserved : ∀ x y : ↥(Kept sites), (rotationPrimalGraph R).Adj x.val y.val →
    (rotationPrimalGraph rotation).Adj (retained.symm x) (retained.symm y)
  darts : Fintype.card rotation.D + 6 * Fintype.card I = Fintype.card R.D
  parity : ∀ v : Vertex, degree rotation v % 2 =
    (degree R (retained v).val + ∑ i : I, (sites i).contribution (retained v).val) % 2

attribute [instance] ParityOutput.vertexFinite ParityOutput.vertexDecidable
  ParityOutput.edgeFinite ParityOutput.edgeDecidable

/-- Actual spherical output and its full joint parity, with no cancellation
or colouring hypothesis. -/
theorem parity_output_exists (geometry : Geometry R) (independent : Independent R sites) :
    Nonempty (ParityOutput R sites) := by
  generalize count : Fintype.card I = k
  induction k using Nat.strong_induction_on generalizing V E I with
  | _ k ih =>
    rcases isEmpty_or_nonempty I with empty | inhabited
    · letI : IsEmpty I := empty
      refine ⟨{
        Vertex := V
        Edge := E
        rotation := R
        geometry := geometry
        retained := ?_
        preserved := ?_
        darts := ?_
        parity := ?_ }⟩
      · exact ⟨fun x => ⟨x,fun i => isEmptyElim i⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
      · exact fun _ _ adjacent => adjacent
      · simp
      · intro v
        simp
    · letI : Nonempty I := inhabited
      let a : I := Classical.choice inhabited
      have smaller : Fintype.card (Remaining a) < k := by
        rw [← count]
        exact Fintype.card_subtype_lt (x := a) (by simp)
      obtain ⟨out⟩ := ih (Fintype.card (Remaining a)) smaller
        ((sites a).fill geometry) (remaining sites geometry independent a)
        ((sites a).sphere geometry) (remaining_independent sites geometry independent a) rfl
      refine ⟨{
        Vertex := out.Vertex
        Edge := out.Edge
        rotation := out.rotation
        geometry := out.geometry
        retained := out.retained.trans (retainedEquiv sites geometry independent a).symm
        preserved := ?_
        darts := ?_
        parity := ?_ }⟩
      · intro x y adjacent
        apply out.preserved
        have edge := FanHoleStar.edge_preserved_away R (sites a).dart geometry
          (sites a).arity (sites a).allowed (sites a).boundary
          (x.property a) (y.property a) adjacent
        have first : FanHoleStar.vertexLabel (n := FanHoleStencil.size (sites a).hexagon)
            R (sites a).dart x.val = (retainedVertex R geometry sites independent a x).val :=
          Subtype.ext (FanHoleStar.label_retained R (sites a).dart ⟨x.val,x.property a⟩)
        have second : FanHoleStar.vertexLabel (n := FanHoleStencil.size (sites a).hexagon)
            R (sites a).dart y.val = (retainedVertex R geometry sites independent a y).val :=
          Subtype.ext (FanHoleStar.label_retained R (sites a).dart ⟨y.val,y.property a⟩)
        rw [first,second] at edge
        exact edge
      · have step := FanHoleStar.filled_dart_count R (sites a).dart geometry
          (sites a).arity (sites a).allowed (sites a).boundary
        have rest := out.darts
        have cardinal := remaining_card a
        change Fintype.card ((sites a).fill geometry).D + 6 = Fintype.card R.D at step
        omega
      · intro v
        have rest := out.parity v
        have step := (sites a).parity geometry (out.retained v).val
        have sums :
            (∑ i : Remaining a,
              (remaining sites geometry independent a i).contribution (out.retained v).val) =
            ∑ i : Remaining a, (sites i.val).contribution (out.retained v).val.val := by
          apply Finset.sum_congr rfl
          intro i _
          exact remaining_contribution sites geometry independent a i (out.retained v).val
        rw [sums] at rest
        have split := sum_split (fun i => (sites i).contribution (out.retained v).val.val) a
        change degree out.rotation v % 2 =
          (degree R (out.retained v).val.val +
            ∑ i : I, (sites i).contribution (out.retained v).val.val) % 2
        omega

/-- A nonempty selected family gives strict descent in actual darts. -/
theorem ParityOutput.strict_darts (out : ParityOutput R sites) [Nonempty I] :
    Fintype.card out.rotation.D < Fintype.card R.D := by
  have positive := Fintype.card_pos (α := I)
  have exactCount := out.darts
  omega

/-- The previously proved Eulerian output is recovered exactly when the joint
parity equation closes. -/
def ParityOutput.eulerian (out : ParityOutput R sites) (cancel : Cancel sites) :
    Output R sites where
  Vertex := out.Vertex
  Edge := out.Edge
  rotation := out.rotation
  geometry := out.geometry
  even := by
    intro v
    apply Nat.even_iff.mpr
    rw [out.parity]
    exact cancel (out.retained v).val (out.retained v).property
  retained := out.retained
  preserved := out.preserved
  darts := out.darts

end
end FourColor.FanHoleBatch
