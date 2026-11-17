import MettapediaFourColor.NativeTwoSeamCapFaces

/-!
# Exact triangular-incidence counts at a native two-seam split

The original triangular darts on the selected side supply the normalized
degrees. The hub contributes exactly two; every off-seam shore vertex
contributes its whole original native star. The discarded digon contributes
no triangular incidence.
-/
namespace FourColor.NativeTwoSeamTriangleCounts

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere EulerianFourStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4)
  (repeated : neighbour R d 0 = neighbour R d 2)
  (side : OrbitFace R → Prop) (separates : NativeRepeatedCoreSplit.Cut R d side)

local notation "s" => NativeFaceShores.left R (NativeRepeatedCoreSplit.boundary R d) side
local notation "f" => NativeTwoSeamFaces.facial R d side

def triangles (v : V) : Finset R.D :=
  Finset.univ.filter (fun x => side (dartOrbitFace R x) ∧ R.vertOf x = v)

include geometry four repeated separates in
theorem three_iff (x : NativeInducedShore.Dart R s) :
    (f) ((f) ((f) x)) = x ↔ side (dartOrbitFace R x.val) := by
  constructor
  · intro three
    by_contra outside
    have two := NativeTwoSeamCapFaces.opposite_period R d geometry four repeated side
      separates x outside
    rw [two] at three
    exact NativeTwoSeamCapFaces.face_ne R d side x three
  · exact NativeTwoSeamCapFaces.true_period R d geometry side x

include geometry four repeated separates in
theorem labelled_count (v : V) :
    Nat.card {x : NativeInducedShore.Dart R s //
      (f) ((f) ((f) x)) = x ∧ R.vertOf x.val = v} = (triangles R side v).card := by
  rw [Nat.card_eq_fintype_card]
  calc
    _ = (Finset.univ.filter (fun x : NativeInducedShore.Dart R s =>
        (f) ((f) ((f) x)) = x ∧ R.vertOf x.val = v)).card :=
      Fintype.card_of_subtype _ (fun _ => by simp)
    _ = _ := by
      apply Finset.card_bij (fun x _ => x.val)
      · intro x member
        obtain ⟨period,label⟩ := (Finset.mem_filter.mp member).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (three_iff R d geometry four repeated side separates x).mp period,label⟩
      · intro a _ b _ same
        exact Subtype.ext same
      · intro x member
        obtain ⟨inside,label⟩ := (Finset.mem_filter.mp member).2
        let y : NativeInducedShore.Dart R s :=
          ⟨x,NativeTwoSeamFaces.side_kept R d side x inside⟩
        exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (three_iff R d geometry four repeated side separates y).mpr inside,label⟩,rfl⟩

include geometry repeated separates in
theorem off_boundary (v : V) (member : v ∈ s)
    (outside : v ∉ NativeRepeatedCoreSplit.boundary R d) :
    (triangles R side v).card = degree R v := by
  unfold triangles EulerianSphere.degree RotationSystem.dartsAt
  congr 1
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · exact And.right
  · intro source
    have inside := (NativeFaceShores.left_iff R geometry
      (NativeRepeatedCoreSplit.boundary R d) (NativeRepeatedCoreSplit.cut R d) side
      (NativeRepeatedCoreSplit.endpoints R d repeated) separates x
      (by simpa only [source] using outside)).mp (by simpa only [source] using member)
    exact ⟨inside,source⟩

include geometry four separates in
theorem spoke_sides :
    (side (dartOrbitFace R (spoke R d 0)) ↔ side (dartOrbitFace R (spoke R d 3))) ∧
    (side (dartOrbitFace R (spoke R d 1)) ↔ side (dartOrbitFace R (spoke R d 2))) ∧
    ((side (dartOrbitFace R (spoke R d 0)) ∧ ¬ side (dartOrbitFace R (spoke R d 1))) ∨
      (side (dartOrbitFace R (spoke R d 1)) ∧ ¬ side (dartOrbitFace R (spoke R d 0)))) := by
  have free (i : Fin 4) (first : i ≠ 0) (second : i ≠ 2) :
      R.edgeOf (spoke R d i) ∉ NativeRepeatedCoreSplit.cut R d := by
    simp only [NativeRepeatedCoreSplit.cut,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨fun same => first (NativeRepeatedCoreSplit.spoke_edge_injective R d geometry four same),
      fun same => second (NativeRepeatedCoreSplit.spoke_edge_injective R d geometry four same)⟩
  have pair (i : Fin 4) (first : i ≠ 0) (second : i ≠ 2) :
      side (dartOrbitFace R (spoke R d i)) ↔ side (dartOrbitFace R (spoke R d (i+1))) := by
    have same := NativeFaceShores.off_edge R (NativeRepeatedCoreSplit.cut R d) side separates
      (spoke R d i) (free i first second)
    have face := congrArg (dartOrbitFace R) (face_reverse R d geometry four i)
    simp only [dartOrbitFace_phi_eq] at face
    change side (dartOrbitFace R (spoke R d i)) ↔ side (dartOrbitFace R (reverse R d i)) at same
    rw [face] at same
    exact same
  have mixed := (separates (spoke R d 0)).mp (by simp [NativeRepeatedCoreSplit.cut])
  have face := congrArg (dartOrbitFace R) (face_reverse R d geometry four 0)
  simp only [dartOrbitFace_phi_eq] at face
  change _ = dartOrbitFace R (spoke R d 1) at face
  change (side (dartOrbitFace R (spoke R d 0)) ∧
      ¬ side (dartOrbitFace R (reverse R d 0))) ∨
    (side (dartOrbitFace R (reverse R d 0)) ∧
      ¬ side (dartOrbitFace R (spoke R d 0))) at mixed
  rw [face] at mixed
  exact ⟨(pair 3 (by decide) (by decide)).symm,pair 1 (by decide) (by decide),mixed⟩

include geometry four separates in
theorem hub : (triangles R side (R.vertOf d)).card = 2 := by
  let selected : Finset (Fin 4) := Finset.univ.filter
    (fun i => side (dartOrbitFace R (spoke R d i)))
  have count : selected.card = (triangles R side (R.vertOf d)).card := by
    apply Finset.card_bij (fun i _ => spoke R d i)
    · intro i member
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp member).2,
        spoke_source R d i⟩
    · intro i _ j _ same
      exact spoke_injective R d geometry four same
    · intro x member
      obtain ⟨inside,source⟩ := (Finset.mem_filter.mp member).2
      obtain ⟨i,same⟩ := NativeTwoSeamFaces.exists_spoke R d geometry four x source
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,same ▸ inside⟩,same⟩
  obtain ⟨a,b,mixed⟩ := spoke_sides R d geometry four side separates
  have two : selected.card = 2 := by
    rcases mixed with forward | backward
    · have eq : selected = {0,3} := by
        ext i
        fin_cases i <;> simp only [selected,Finset.mem_filter,Finset.mem_univ,true_and,
          Finset.mem_insert,Finset.mem_singleton] <;> simp_all
      rw [eq]
      exact Finset.card_pair (by decide)
    · have eq : selected = {1,2} := by
        ext i
        fin_cases i <;> simp only [selected,Finset.mem_filter,Finset.mem_univ,true_and,
          Finset.mem_insert,Finset.mem_singleton] <;> simp_all
      rw [eq]
      exact Finset.card_pair (by decide)
  exact count.symm.trans two

end
end FourColor.NativeTwoSeamTriangleCounts
