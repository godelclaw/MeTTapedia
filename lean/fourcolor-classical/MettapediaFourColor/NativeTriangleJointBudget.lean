import MettapediaFourColor.NativeTriangleCapFrame

/-!
# The two native cap interiors share the original odd-vertex resource

Every odd off-seam cap vertex has its unchanged source degree. Its source
label is injective. The two images are disjoint because the shores meet
only on the chosen triangle. Thus their joint interior count is bounded
by the original odd count, before the adaptive cap operation is selected.
-/
namespace FourColor.NativeTriangleJointBudget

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
  (chord : R.D) (chordSource : R.vertOf chord = neighbour R d 0)
  (chordTarget : R.vertOf (R.alpha chord) = neighbour R d 2)
  (side : OrbitFace R → Prop) (separates : NativeBlockedTriangleSplit.Cut R d chord side)

local notation "bdy" => NativeBlockedTriangleSplit.boundary R d
local notation "cut" => NativeBlockedTriangleSplit.cut R d chord
local notation "S" => NativeTriangleSideGeometry.raw R d chord side separates
local notation "outer" => NativeTriangleSideGeometry.outer R d chord side separates

def opposite : OrbitFace R → Prop := fun f => ¬ side f

theorem opposite_shore :
    NativeFaceShores.left R bdy (opposite R side) = NativeFaceShores.right R bdy side := by
  ext v
  simp only [NativeFaceShores.left,NativeFaceShores.right,opposite]

include separates in
theorem reverse : NativeBlockedTriangleSplit.Cut R d chord (opposite R side) := by
  intro x
  have old := separates x
  change R.edgeOf x ∈ cut ↔
    (¬ side (dartOrbitFace R x) ∧ ¬ ¬ side (dartOrbitFace R (R.alpha x))) ∨
    (¬ side (dartOrbitFace R (R.alpha x)) ∧ ¬ ¬ side (dartOrbitFace R x))
  tauto

def odd : Finset (Vertex R side) :=
  Finset.univ.filter (fun v => v.val ∉ bdy ∧ Odd (degree (S) v))

def image : Finset V := (odd R d chord side separates).image Subtype.val

theorem image_card : (image R d chord side separates).card =
    (odd R d chord side separates).card :=
  Finset.card_image_of_injective _ Subtype.val_injective

include geometry chordSource chordTarget separates in
theorem image_member (v : V) (inside : v ∈ image R d chord side separates) :
    v ∈ NativeFaceShores.left R bdy side ∧ v ∉ bdy ∧
      v ∈ NativeCoreParity.oddOutside R (neighbour R d 0) := by
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp inside
  obtain ⟨outside,isOdd⟩ := (Finset.mem_filter.mp hw).2
  have oldOdd : Odd (degree R w.val) :=
    NativeTriangleSideGeometry.degree_unchanged R d geometry chord chordSource chordTarget
      side separates w outside ▸ isOdd
  refine ⟨NativeFaceSideShore.member R bdy side w,outside,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,oldOdd⟩⟩
  intro equal
  exact outside (by rw [equal]; simp [NativeBlockedTriangleSplit.boundary])

include geometry chordSource chordTarget separates in
theorem joint :
    (odd R d chord side separates).card +
      (odd R d chord (opposite R side) (reverse R d chord side separates)).card ≤
        (NativeCoreParity.oddOutside R (neighbour R d 0)).card := by
  let other := opposite R side
  have reverse := reverse R d chord side separates
  let left := image R d chord side separates
  let right := image R d chord other reverse
  have disjoint : Disjoint left right := by
    apply Finset.disjoint_left.mpr
    intro v vl vr
    obtain ⟨first,outside,_⟩ := image_member R d geometry chord chordSource chordTarget
      side separates v vl
    obtain ⟨second,_,_⟩ := image_member R d geometry chord chordSource chordTarget
      other reverse v vr
    rw [opposite_shore R d side] at second
    exact outside (NativeTriangleSideGeometry.shared R d geometry chord chordSource chordTarget
      side separates ▸ Finset.mem_inter.mpr ⟨first,second⟩)
  have subset : left ∪ right ⊆ NativeCoreParity.oddOutside R (neighbour R d 0) := by
    intro v hv
    rcases Finset.mem_union.mp hv with first | second
    · exact (image_member R d geometry chord chordSource chordTarget side separates v first).2.2
    · exact (image_member R d geometry chord chordSource chordTarget other reverse v second).2.2
  have count := Finset.card_le_card subset
  rw [Finset.card_union_of_disjoint disjoint] at count
  simpa only [left,right,image_card,other] using count

theorem interior_eq (i : Fin 3)
    (label : (NativeThreeStar.neighbour (S) outer i).val = neighbour R d 2) :
    NativeTriangleAdaptiveBudget.interiorOdd (S) outer i =
    odd R d chord side separates := by
  ext v
  simp only [NativeTriangleAdaptiveBudget.interiorOdd,odd,Finset.mem_filter,
    Finset.mem_univ,true_and,
    NativeTriangleCapFrame.boundary_iff R d chord side separates i label v]

end
end FourColor.NativeTriangleJointBudget
