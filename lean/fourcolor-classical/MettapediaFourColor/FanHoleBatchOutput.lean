import MettapediaFourColor.FanHoleBatchColouring

/-!
# One native Eulerian output for a joint fan filling

The output retains exactly the original undeleted vertices and every edge
between them. Its native dart count drops by six for each selected centre.
The construction uses actual spherical maps throughout the finite induction.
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
structure Output where
  Vertex : Type u
  Edge : Type v
  [vertexFinite : Fintype Vertex]
  [vertexDecidable : DecidableEq Vertex]
  [edgeFinite : Fintype Edge]
  [edgeDecidable : DecidableEq Edge]
  rotation : RotationSystem.{u, v, w} Vertex Edge
  geometry : Geometry rotation
  even : EvenDegrees rotation
  retained : Vertex ≃ ↥(Kept sites)
  preserved : ∀ x y : ↥(Kept sites), (rotationPrimalGraph R).Adj x.val y.val →
    (rotationPrimalGraph rotation).Adj (retained.symm x) (retained.symm y)
  darts : Fintype.card rotation.D + 6 * Fintype.card I = Fintype.card R.D

attribute [instance] Output.vertexFinite Output.vertexDecidable Output.edgeFinite Output.edgeDecidable

variable {R}

def retainedEquiv (geometry : Geometry R) (independent : Independent R sites) (a : I) :
    ↥(Kept sites) ≃ ↥(Kept (remaining sites geometry independent a)) where
  toFun := retainedVertex R geometry sites independent a
  invFun v := ⟨v.val.val,(remaining_kept sites geometry independent a v.val).mp v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem remaining_card (a : I) : Fintype.card (Remaining a) + 1 = Fintype.card I := by
  have split := sum_split (fun _ : I => (1 : ℕ)) a
  simpa [Nat.add_comm] using split

variable (R)

/-- Joint parity cancellation constructs one actual smaller Eulerian sphere.
The theorem assumes neither a colouring nor a reduction sequence. -/
theorem output_exists (geometry : Geometry R) (independent : Independent R sites)
    (cancel : Cancel sites) : Nonempty (Output R sites) := by
  generalize count : Fintype.card I = k
  induction k using Nat.strong_induction_on generalizing V E I with
  | h k ih =>
    rcases isEmpty_or_nonempty I with empty | inhabited
    · letI : IsEmpty I := empty
      refine ⟨{
        Vertex := V
        Edge := E
        rotation := R
        geometry := geometry
        even := ?_
        retained := ?_
        preserved := ?_
        darts := ?_ }⟩
      · intro x
        have valid := cancel x (fun i => isEmptyElim i)
        simp only [Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero] at valid
        exact Nat.even_iff.mpr valid
      · exact ⟨fun x => ⟨x,fun i => isEmptyElim i⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
      · exact fun _ _ adjacent => adjacent
      · simp
    · letI : Nonempty I := inhabited
      let a : I := Classical.choice inhabited
      have smaller : Fintype.card (Remaining a) < k := by
        rw [← count]
        exact Fintype.card_subtype_lt (x := a) (by simp)
      obtain ⟨out⟩ := ih (Fintype.card (Remaining a)) smaller
        ((sites a).fill geometry) (remaining sites geometry independent a)
        ((sites a).sphere geometry) (remaining_independent sites geometry independent a)
        (remaining_cancel sites geometry independent cancel a) rfl
      refine ⟨{
        Vertex := out.Vertex
        Edge := out.Edge
        rotation := out.rotation
        geometry := out.geometry
        even := out.even
        retained := out.retained.trans (retainedEquiv sites geometry independent a).symm
        preserved := ?_
        darts := ?_ }⟩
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

/-- A nonempty selected family gives strict descent in actual darts. -/
theorem Output.strict_darts (out : Output R sites) [Nonempty I] :
    Fintype.card out.rotation.D < Fintype.card R.D := by
  have positive := Fintype.card_pos (α := I)
  have exactCount := out.darts
  omega

end
end FourColor.FanHoleBatch
