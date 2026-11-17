import MettapediaFourColor.NativeTriangleSideGeometry
import MettapediaFourColor.NativeTwoSeamFaces

/-!
# A blocked four-star becomes a three-valent hub on each cap

The two cut spokes are retained on both sides. Exactly one of the other
two spokes is retained. This is a statement about the original four dart
occurrences and their face sides, including repeated boundary edges.
-/
namespace FourColor.NativeTriangleHubDegree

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

local notation "cut" => NativeBlockedTriangleSplit.cut R d chord
local notation "S" => NativeTriangleSideGeometry.raw R d chord side separates
local notation "outer" => NativeTriangleSideGeometry.outer R d chord side separates

include geometry four chordSource chordTarget separates in
theorem spoke_sides :
    (side (dartOrbitFace R (spoke R d 0)) ↔ side (dartOrbitFace R (spoke R d 3))) ∧
    (side (dartOrbitFace R (spoke R d 1)) ↔ side (dartOrbitFace R (spoke R d 2))) ∧
    ((side (dartOrbitFace R (spoke R d 0)) ∧ ¬ side (dartOrbitFace R (spoke R d 1))) ∨
      (side (dartOrbitFace R (spoke R d 1)) ∧ ¬ side (dartOrbitFace R (spoke R d 0)))) := by
  have free (i : Fin 4) (first : i ≠ 0) (second : i ≠ 2) : R.edgeOf (spoke R d i) ∉ cut := by
    simp only [NativeBlockedTriangleSplit.cut,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨fun same => first (NativeRepeatedCoreSplit.spoke_edge_injective R d geometry four same),
      fun same => second (NativeRepeatedCoreSplit.spoke_edge_injective R d geometry four same),
      NativeBlockedTriangleSplit.spoke_ne_chord R d chord chordSource chordTarget i⟩
  have pair (i : Fin 4) (first : i ≠ 0) (second : i ≠ 2) :
      side (dartOrbitFace R (spoke R d i)) ↔ side (dartOrbitFace R (spoke R d (i+1))) := by
    have same := NativeFaceShores.off_edge R cut side separates
      (spoke R d i) (free i first second)
    have face := congrArg (dartOrbitFace R) (face_reverse R d geometry four i)
    simp only [dartOrbitFace_phi_eq] at face
    change side (dartOrbitFace R (spoke R d i)) ↔ side (dartOrbitFace R (reverse R d i)) at same
    rw [face] at same
    exact same
  have mixed := (separates (spoke R d 0)).mp (by simp [NativeBlockedTriangleSplit.cut])
  have face := congrArg (dartOrbitFace R) (face_reverse R d geometry four 0)
  simp only [dartOrbitFace_phi_eq] at face
  change _ = dartOrbitFace R (spoke R d 1) at face
  change (side (dartOrbitFace R (spoke R d 0)) ∧
      ¬ side (dartOrbitFace R (reverse R d 0))) ∨
    (side (dartOrbitFace R (reverse R d 0)) ∧
      ¬ side (dartOrbitFace R (spoke R d 0))) at mixed
  rw [face] at mixed
  exact ⟨(pair 3 (by decide) (by decide)).symm,pair 1 (by decide) (by decide),mixed⟩

include geometry four in
theorem kept_spoke (i : Fin 4) : keep R side (spoke R d i) ↔
    side (dartOrbitFace R (spoke R d i)) ∨ side (dartOrbitFace R (spoke R d (i+1))) := by
  have face := congrArg (dartOrbitFace R) (face_reverse R d geometry four i)
  simp only [dartOrbitFace_phi_eq] at face
  change _ = dartOrbitFace R (spoke R d (i+1)) at face
  exact or_congr Iff.rfl (congrArg side face).to_iff

include geometry four chordSource chordTarget separates in
theorem hub_three : degree (S) ((S).vertOf outer) = 3 := by
  let selected : Finset (Fin 4) := Finset.univ.filter (fun i => keep R side (spoke R d i))
  have count : selected.card =
      (Finset.univ.filter (fun x : R.D => keep R side x ∧ R.vertOf x = R.vertOf d)).card := by
    apply Finset.card_bij (fun i _ => spoke R d i)
    · intro i member
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp member).2,
        spoke_source R d i⟩
    · intro i _ j _ same
      exact spoke_injective R d geometry four same
    · intro x member
      obtain ⟨kept,label⟩ := (Finset.mem_filter.mp member).2
      obtain ⟨i,same⟩ := NativeTwoSeamFaces.exists_spoke R d geometry four x label
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,same ▸ kept⟩,same⟩
  obtain ⟨a,b,mixed⟩ := spoke_sides R d geometry four chord chordSource chordTarget side separates
  have three : selected.card = 3 := by
    rcases mixed with forward | backward
    · have eq : selected = {0,2,3} := by
        ext i
        fin_cases i <;> simp only [selected,Finset.mem_filter,Finset.mem_univ,true_and,
          Finset.mem_insert,Finset.mem_singleton,kept_spoke R d geometry four side] <;> simp_all
      rw [eq]
      decide
    · have eq : selected = {0,1,2} := by
        ext i
        fin_cases i <;> simp only [selected,Finset.mem_filter,Finset.mem_univ,true_and,
          Finset.mem_insert,Finset.mem_singleton,kept_spoke R d geometry four side] <;> simp_all
      rw [eq]
      decide
  rw [EulerianDartDeletion.degree_eq]
  exact count.symm.trans three

end
end FourColor.NativeTriangleHubDegree
