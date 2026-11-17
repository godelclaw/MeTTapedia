import MettapediaFourColor.NativeTriangleHubDegree
import MettapediaFourColor.NativeTriangleAdaptiveBudget

/-!
# Exact seam observation and inherited degree frame on a native triangle cap

The third selected seam vertex can have either cyclic position. Both
orientations use the same actual source labels. Native degrees do not
increase, and every vertex remote from the marked core retains its whole
old degree because the shared boundary is a clique.
-/
namespace FourColor.NativeTriangleCapFrame

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere EulerianFourStar NativeFaceSideRotation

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
local notation "S" => NativeTriangleSideGeometry.raw R d chord side separates
local notation "outer" => NativeTriangleSideGeometry.outer R d chord side separates
local notation "core" => NativeThreeStar.neighbour (S) outer 0

theorem label_core : (core).val = neighbour R d 0 := rfl

def oppositeSpoke : NativeFaceSideRotation.Dart R side :=
  ⟨spoke R d 2,cut_kept R side cut separates _ (by simp [NativeBlockedTriangleSplit.cut])⟩

include geometry four chordSource chordTarget separates in
theorem orientation : ∃ i : Fin 3, i ≠ 0 ∧
    (NativeThreeStar.neighbour (S) outer i).val = neighbour R d 2 := by
  have sphere := NativeTriangleSideGeometry.spherical R d geometry four chord chordSource
    chordTarget side separates
  have three := NativeTriangleHubDegree.hub_three R d geometry four chord chordSource
    chordTarget side separates
  obtain ⟨i,same⟩ := NativeThreeStar.hub_dart (S) outer sphere three
    (oppositeSpoke R d chord side separates) (Subtype.ext (spoke_source R d 2))
  have label : (NativeThreeStar.neighbour (S) outer i).val = neighbour R d 2 :=
    congrArg (fun x : (S).D => ((S).vertOf ((S).alpha x)).val) same
  refine ⟨i,?_,label⟩
  intro zero
  rw [zero,label_core] at label
  have different := R.no_self_loops chord
  rw [chordSource,chordTarget] at different
  exact different label

theorem boundary_iff (i : Fin 3)
    (label : (NativeThreeStar.neighbour (S) outer i).val = neighbour R d 2)
    (v : Vertex R side) :
    v ∈ NativeTriangleAdaptiveBudget.boundary (S) outer i ↔ v.val ∈ bdy := by
  simp only [NativeTriangleAdaptiveBudget.boundary,NativeBlockedTriangleSplit.boundary,
    Finset.mem_insert,Finset.mem_singleton,Subtype.ext_iff]
  change (v.val = R.vertOf d ∨ v.val = neighbour R d 0 ∨
    v.val = (NativeThreeStar.neighbour (S) outer i).val) ↔
      (v.val = R.vertOf d ∨ v.val = neighbour R d 0 ∨ v.val = neighbour R d 2)
  rw [label]

include geometry chordSource chordTarget separates in
theorem adjacency (u v : Vertex R side) :
    (rotationPrimalGraph (S)).Adj u v ↔ (rotationPrimalGraph R).Adj u.val v.val :=
  NativeFaceSideShore.adjacency R bdy side cut separates geometry
    (NativeBlockedTriangleSplit.endpoints R d chord chordSource chordTarget)
    (NativeBlockedTriangleSplit.boundary_edges R d chord chordSource chordTarget) outer u v

theorem upper (old : ∀ v, v ≠ neighbour R d 0 → degree R v ≤ 6) :
    ∀ v, v ≠ core → degree (S) v ≤ 6 := by
  intro v away
  have oldAway : v.val ≠ neighbour R d 0 := fun same => away (Subtype.ext same)
  exact (NativeTriangleSideGeometry.degree_le R d chord side separates v).trans (old _ oldAway)

include geometry chordSource chordTarget separates in
theorem remote_minimum
    (old : ∀ v, v ≠ neighbour R d 0 →
      ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) v → 5 ≤ degree R v) :
    ∀ v, v ≠ core → ¬ (rotationPrimalGraph (S)).Adj core v → 5 ≤ degree (S) v := by
  intro v away remote
  have oldAway : v.val ≠ neighbour R d 0 := fun same => away (Subtype.ext same)
  have oldRemote : ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) v.val := fun edge =>
    remote ((adjacency R d geometry chord chordSource chordTarget side separates core v).mpr edge)
  have outside : v.val ∉ bdy := by
    intro seam
    exact oldRemote ((NativeBlockedTriangleSplit.boundary_clique R d chord chordSource
      chordTarget) (by simp [NativeBlockedTriangleSplit.boundary]) seam oldAway.symm)
  rw [NativeTriangleSideGeometry.degree_unchanged R d geometry chord chordSource
    chordTarget side separates v outside]
  exact old _ oldAway oldRemote

end
end FourColor.NativeTriangleCapFrame
