import MettapediaFourColor.NativeBlockedTriangleSplit
import MettapediaFourColor.NativeFaceSideShore

/-!
# Actual smaller spherical caps at a blocked native four-star

The chosen chord and two hub spokes supply a proper triangle separation.
Each cap retains its actual face side, with first-return vertex rotations.
The underlying graph is the induced shore graph even when the seam has
parallel edges. Connectedness, triangularity and strict actual dart descent
are supplied from the source geometry, without colouring assumptions.
-/
namespace FourColor.NativeTriangleSideGeometry

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere EulerianFourStar CliqueSeparatorColouring

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4) (chord : R.D)
  (chordSource : R.vertOf chord = neighbour R d 0)
  (chordTarget : R.vertOf (R.alpha chord) = neighbour R d 2)
  (side : OrbitFace R → Prop) (separates : NativeBlockedTriangleSplit.Cut R d chord side)

local notation "bdy" => NativeBlockedTriangleSplit.boundary R d
local notation "cut" => NativeBlockedTriangleSplit.cut R d chord
local notation "s" => NativeFaceShores.left R bdy side
local notation "t" => NativeFaceShores.right R bdy side

def outer : NativeFaceSideRotation.Dart R side :=
  ⟨d,NativeFaceSideRotation.cut_kept R side cut separates d (by
    change R.edgeOf (spoke R d 0) ∈ cut
    simp [NativeBlockedTriangleSplit.cut])⟩

abbrev raw := NativeFaceSideRotation.rotation R side (outer R d chord side separates)

include geometry four chordSource chordTarget separates in
theorem shore_split : Split (rotationPrimalGraph R) Finset.univ s t := by
  have small : (bdy).card ≤ 3 := Finset.card_le_three
  have first := NativeBlockedTriangleSplit.rim_off R d geometry four 1 (Or.inl rfl)
  have second := NativeBlockedTriangleSplit.rim_off R d geometry four 3 (Or.inr rfl)
  have finish := NativeFaceShores.proper_split R geometry bdy cut side
    (NativeBlockedTriangleSplit.endpoints R d chord chordSource chordTarget) separates
    (NativeBlockedTriangleSplit.boundary_clique R d chord chordSource chordTarget) small
  rcases NativeBlockedTriangleSplit.rim_sides R d geometry four chord chordSource
    chordTarget side separates with forward | backward
  · exact finish _ _ first second forward.1 forward.2
  · exact finish _ _ second first backward.1 backward.2

include geometry chordSource chordTarget separates in
theorem shared : s ∩ t = bdy :=
  NativeFaceShores.intersection R geometry bdy cut side
    (NativeBlockedTriangleSplit.endpoints R d chord chordSource chordTarget) separates

def graphIso : rotationPrimalGraph (raw R d chord side separates) ≃g
    (rotationPrimalGraph R).induce (s : Set V) :=
  NativeFaceSideShore.graphIso R bdy side cut separates
    (NativeBlockedTriangleSplit.boundary_incident R d chord) geometry
    (NativeBlockedTriangleSplit.endpoints R d chord chordSource chordTarget)
    (NativeBlockedTriangleSplit.boundary_edges R d chord chordSource chordTarget)
    (outer R d chord side separates)

include geometry four chordSource chordTarget separates in
theorem connected : (rotationPrimalGraph (raw R d chord side separates)).Connected := by
  apply (graphIso R d geometry chord chordSource chordTarget side separates).connected_iff.mpr
  apply CliqueShoreGeometry.connected_left _
    (shore_split R d geometry four chord chordSource chordTarget side separates) geometry.connected
  rw [shared R d geometry chord chordSource chordTarget side separates]
  exact ⟨R.vertOf d,by simp [NativeBlockedTriangleSplit.boundary]⟩

include geometry four chordSource chordTarget separates in
theorem spherical : Geometry (raw R d chord side separates) :=
  NativeFaceSidePlanarity.geometry R side geometry (outer R d chord side separates)
    (connected R d geometry four chord chordSource chordTarget side separates) cut separates
    (NativeBlockedTriangleSplit.cut_width R d geometry four chord chordSource chordTarget)

include geometry four chordSource chordTarget separates in
theorem strict_darts : Nat.card (raw R d chord side separates).D < Nat.card R.D := by
  have split := shore_split R d geometry four chord chordSource chordTarget side separates
  obtain ⟨v,missing⟩ : ∃ v, v ∉ s := by
    by_contra none
    push Not at none
    have all := Finset.eq_univ_of_forall none
    have strict := split.left_strict
    rw [all] at strict
    exact lt_irrefl _ strict
  obtain ⟨x,label⟩ := vertex_surjective R geometry v
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact NativeFaceSideShore.strict_darts R bdy side (outer R d chord side separates) x
    (label ▸ missing)

include geometry chordSource chordTarget separates in
theorem degree_unchanged (v : NativeFaceSideRotation.Vertex R side) (outside : v.val ∉ bdy) :
    degree (raw R d chord side separates) v = degree R v.val :=
  NativeFaceSideShore.degree_unchanged R bdy side cut separates geometry
    (NativeBlockedTriangleSplit.endpoints R d chord chordSource chordTarget)
    (outer R d chord side separates) v outside

theorem degree_le (v : NativeFaceSideRotation.Vertex R side) :
    degree (raw R d chord side separates) v ≤ degree R v.val :=
  NativeFaceSideShore.degree_le R side (outer R d chord side separates) v

include geometry chordSource chordTarget separates in
def colouringOn {C : Type*}
    (colour : (rotationPrimalGraph (raw R d chord side separates)).Coloring C) :
    ColouringOn (rotationPrimalGraph R) s C := by
  let iso := graphIso R d geometry chord chordSource chordTarget side separates
  exact SimpleGraph.Coloring.mk (fun v => colour (iso.symm v))
    (fun adjacent => colour.valid (iso.symm.map_rel_iff.mpr adjacent))

include geometry chordSource chordTarget separates in
theorem colouringOn_apply {C : Type*}
    (colour : (rotationPrimalGraph (raw R d chord side separates)).Coloring C)
    (v : NativeFaceSideRotation.Vertex R side) :
    colouringOn R d geometry chord chordSource chordTarget side separates colour
      ⟨v.val,NativeFaceSideShore.member R bdy side v⟩ = colour v := by
  let iso := graphIso R d geometry chord chordSource chordTarget side separates
  change colour (iso.symm (iso v)) = colour v
  exact congrArg colour (iso.toEquiv.symm_apply_apply v)

end
end FourColor.NativeTriangleSideGeometry
