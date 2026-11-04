import MettapediaFourColor.FanHoleLabels

/-!
# The actual rotation after a fan filling

The hub label and three old edges disappear. The retained spoke darts
become fan diagonals; exterior edges retain their identities. Distinct
boundary vertices prevent loops without an exterior nonadjacency guard.
-/

namespace FourColor.FanHoleStar

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open EulerianSphere EulerianDartGeometry

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : ℕ} [NeZero n]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (arity : degree R (R.vertOf d) = n) (allowed : n = 5 ∨ n = 6)
  (boundary : Function.Injective (neighbour (n := n) R d))

include geometry arity allowed

theorem spoke_fibre : Finset.univ.image (spoke (n := n) R d) =
    R.dartsAt (R.vertOf d) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    simp [RotationSystem.dartsAt,spoke_source R d]
  · rw [Finset.card_image_of_injective _ (spoke_injective R d geometry arity allowed)]
    change degree R (R.vertOf d) ≤ Fintype.card (Fin n)
    simp [arity]

theorem hub_dart (x : R.D) (source : R.vertOf x = R.vertOf d) :
    ∃ i : Fin n, spoke R d i = x := by
  have member : x ∈ R.dartsAt (R.vertOf d) := by
    simp [RotationSystem.dartsAt,source]
  rw [← spoke_fibre R d geometry arity allowed] at member
  obtain ⟨i,_,same⟩ := Finset.mem_image.mp member
  exact ⟨i,same⟩

include boundary

theorem retained_hub_target (x : R.D) (retained : keep (n := n) R d x)
    (source : R.vertOf x = R.vertOf d) :
    ¬ Identified (n := n) R d (R.vertOf (R.alpha x)) := by
  obtain ⟨i,rfl⟩ := hub_dart R d geometry arity allowed x source
  have kept := (keep_chart_iff R d geometry arity allowed boundary (0,i)).mp retained
  change ¬ Identified (n := n) R d (neighbour R d i)
  intro hit
  rcases hit with hub | root
  · exact neighbour_away R d i hub
  · have index := boundary root
    subst i
    exact kept (by simp [erasedPositions])

theorem retained_loopless (x : R.D) (retained : keep (n := n) R d x) :
    label (n := n) R d (R.vertOf x) ≠ label (n := n) R d (R.vertOf (R.alpha x)) := by
  intro same
  rcases equal_labels R d same with old | both
  · exact R.no_self_loops x old
  · obtain ⟨src,dst⟩ := both
    by_cases hub : R.vertOf x = R.vertOf d
    · exact retained_hub_target R d geometry arity allowed boundary x retained hub dst
    by_cases hub' : R.vertOf (R.alpha x) = R.vertOf d
    · have forbidden := retained_hub_target R d geometry arity allowed boundary (R.alpha x)
        (keep_alpha_closed R d allowed x retained) hub'
      rw [R.alpha_involutive] at forbidden
      exact forbidden src
    exact R.no_self_loops x ((src.resolve_left hub).trans (dst.resolve_left hub').symm)

abbrev FillVertex := {v : V // v ≠ R.vertOf d}
abbrev FillEdge := EulerianDartDeletion.Edge R (keep (n := n) R d)
abbrev FillDart := {x : R.D // keep (n := n) R d x}

omit geometry arity allowed boundary in
def vertexLabel (v : V) : FillVertex R d :=
  ⟨label (n := n) R d v,by
    by_cases h : Identified (n := n) R d v
    · rw [(label_eq_first_iff R d v).mpr h]
      exact neighbour_away R d 0
    · simp only [label,ite_eq_right h]
      exact fun e => h (Or.inl e)⟩

/-- One explicit loopless rotation system on the original retained darts. -/
def filled : RotationSystem (FillVertex R d) (FillEdge (n := n) R d) where
  D := FillDart (n := n) R d
  edgeOf := EulerianDartDeletion.edgeLabel R (keep (n := n) R d)
  vertOf x := vertexLabel (n := n) R d (R.vertOf x.val)
  alpha := edge R d allowed
  rho := rotationPerm R d geometry arity allowed boundary
  alpha_involutive x := Subtype.ext (R.alpha_involutive x.val)
  alpha_fixfree x same := R.alpha_fixfree x.val (congrArg Subtype.val same)
  edge_alpha x := Subtype.ext (R.edge_alpha x.val)
  edge_fiber_two e := by
    obtain ⟨x,hx,he⟩ := e.property
    let source : FillDart (n := n) R d := ⟨x,hx⟩
    have same : EulerianDartDeletion.edgeLabel R (keep (n := n) R d) source = e :=
      Subtype.ext he
    rw [← same,EulerianDartDeletion.edge_fibre R (keep (n := n) R d)
      (keep_alpha_closed R d allowed)]
    exact Finset.card_pair (fun h => R.alpha_fixfree x (congrArg Subtype.val h).symm)
  vert_rho x := Subtype.ext (rotation_label (n := n) R d geometry arity allowed boundary x)
  outer := outer R d geometry arity allowed boundary
  no_self_loops x same :=
    retained_loopless R d geometry arity allowed boundary x.val x.property
      (congrArg Subtype.val same)

theorem filled_face (x : FillDart (n := n) R d) :
    (filled R d geometry arity allowed boundary).phi x =
      face R d geometry arity allowed boundary x := by
  change face R d geometry arity allowed boundary (edge R d allowed (edge R d allowed x)) = _
  congr 1
  exact Subtype.ext (R.alpha_involutive x.val)

theorem filled_face_cube (x : FillDart (n := n) R d) :
    (filled R d geometry arity allowed boundary).phi
      ((filled R d geometry arity allowed boundary).phi
        ((filled R d geometry arity allowed boundary).phi x)) = x := by
  simp only [filled_face,face_cube]
  rfl

theorem filled_dart_count :
    Fintype.card (filled R d geometry arity allowed boundary).D + 6 = Fintype.card R.D :=
  dart_count R d geometry arity allowed boundary

theorem filled_strict_darts :
    Fintype.card (filled R d geometry arity allowed boundary).D < Fintype.card R.D := by
  have count := filled_dart_count R d geometry arity allowed boundary
  omega

end
end FourColor.FanHoleStar
