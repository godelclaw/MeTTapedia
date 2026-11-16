import MettapediaFourColor.FivePortLayerReflection
import Mettapedia.GraphTheory.FourColor.Compositional.BoundaryColorOrbit

/-!
# A five-port support invariant retains literal compatible witnesses

There are five primary and five secondary nonzero colour orbits. A support
which contains all primary types, or at least six types altogether, meets
every other such support. Global colour transport gives literal agreement
of the two complete proper colourings on all five shared ports.

This is the semantic consumer for a proposed ten-cycle layer invariant.
It does not assert that a native shore supplies that invariant.
-/
namespace FourColor.FivePortJointSupport

open Mettapedia.GraphTheory.FourColor
open Compositional BoundaryKempeSwitch BoundaryColorOrbit
open GoertzelV24PortTangleGluing GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24PortTangleGluing.PortTangle

noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Kind := FivePortLayerReflection.TypeIndex

abbrev primaryKinds : Finset Kind := FivePortLayerReflection.decode FivePortLayerCode.base

abbrev Good := FivePortLayerReflection.Good

theorem primary_card : primaryKinds.card = 5 := by decide +kernel

theorem cardinality (support : Finset Kind) (good : Good support) : 5 ≤ support.card := by
  rcases good with primary | large
  · have bound := Finset.card_le_card primary
    rwa [primary_card] at bound
  · omega

theorem intersect_of_large (left right : Finset Kind)
    (large : 10 < left.card + right.card) : ∃ kind, kind ∈ left ∧ kind ∈ right := by
  by_contra noCommon
  have separate : Disjoint left right := by
    apply Finset.disjoint_left.mpr
    intro kind onLeft onRight
    exact noCommon ⟨kind,onLeft,onRight⟩
  have unionBound := Finset.card_le_card (Finset.subset_univ (left ∪ right))
  have total : (Finset.univ : Finset Kind).card = 10 := by decide +kernel
  rw [Finset.card_union_of_disjoint separate,total] at unionBound
  omega

theorem intersect (left right : Finset Kind) (leftGood : Good left) (rightGood : Good right) :
    ∃ kind, kind ∈ left ∧ kind ∈ right := by
  have leftSize := cardinality left leftGood
  have rightSize := cardinality right rightGood
  rcases leftGood with leftPrimary | leftLarge
  · rcases rightGood with rightPrimary | rightLarge
    · have base : (0 : Kind) ∈ primaryKinds := by decide +kernel
      exact ⟨0,leftPrimary base,rightPrimary base⟩
    · exact intersect_of_large left right (by omega)
  · exact intersect_of_large left right (by omega)

/-- Lexicographic enumeration of the unordered singleton positions. -/
def pair : Kind → Fin 5 × Fin 5
  | 0 => (0,1) | 1 => (0,2) | 2 => (0,3) | 3 => (0,4) | 4 => (1,2)
  | 5 => (1,3) | 6 => (1,4) | 7 => (2,3) | 8 => (2,4) | 9 => (3,4)

def rawWord (kind : Kind) (i : Fin 5) : Color :=
  if i = (pair kind).1 then blue else if i = (pair kind).2 then purple else red

theorem rawWord_nonzero (kind : Kind) (i : Fin 5) : rawWord kind i ≠ 0 := by
  unfold rawWord
  split_ifs <;> decide

/-- A canonical word retains all five coordinates simultaneously. -/
def canonical (kind : Kind) : Fin 5 → {colour : Color // colour ≠ 0} :=
  fun i => ⟨rawWord kind i,rawWord_nonzero kind i⟩

def types (support : Set (Fin 5 → {colour : Color // colour ≠ 0})) : Finset Kind :=
  Finset.univ.filter (fun kind => canonical kind ∈ support)

@[simp] theorem mem_types
    (support : Set (Fin 5 → {colour : Color // colour ≠ 0})) (kind : Kind) :
    kind ∈ types support ↔ canonical kind ∈ support := by simp [types]

universe u v
variable {V I P : Type u} {V' I' P' : Type v}

theorem common_word
    (leftOrder : Fin 5 ≃ P) (leftTangle : PortTangle V I P)
    (rightOrder : Fin 5 ≃ P') (rightTangle : PortTangle V' I' P')
    (leftGood : Good (types (supportInCoordinates leftOrder leftTangle)))
    (rightGood : Good (types (supportInCoordinates rightOrder rightTangle))) :
    ∃ common, common ∈ supportInCoordinates leftOrder leftTangle ∧
      common ∈ supportInCoordinates rightOrder rightTangle := by
  obtain ⟨kind,onLeft,onRight⟩ := intersect _ _ leftGood rightGood
  exact ⟨canonical kind,(mem_types _ _).mp onLeft,(mem_types _ _).mp onRight⟩

/-- Complete fields on the two actual tangles agree at every seam port. -/
theorem compatible_fields
    (leftOrder : Fin 5 ≃ P) (leftTangle : PortTangle V I P)
    (rightOrder : Fin 5 ≃ P') (rightTangle : PortTangle V' I' P')
    (leftGood : Good (types (supportInCoordinates leftOrder leftTangle)))
    (rightGood : Good (types (supportInCoordinates rightOrder rightTangle))) :
    ∃ left : Coloring leftTangle, ∃ right : Coloring rightTangle,
      IsProper left ∧ IsProper right ∧
      ∀ i, word left (leftOrder i) = word right (rightOrder i) := by
  obtain ⟨common,leftSupported,rightSupported⟩ :=
    common_word leftOrder leftTangle rightOrder rightTangle leftGood rightGood
  obtain ⟨left,leftProper,leftWord⟩ := leftSupported
  obtain ⟨right,rightProper,rightWord⟩ := rightSupported
  refine ⟨left,right,leftProper,rightProper,?_⟩
  intro i
  have leftValue : word left (leftOrder i) = (common i).val := by
    simpa only [Equiv.symm_apply_apply] using congrFun leftWord (leftOrder i)
  have rightValue : word right (rightOrder i) = (common i).val := by
    simpa only [Equiv.symm_apply_apply] using congrFun rightWord (rightOrder i)
  exact leftValue.trans rightValue.symm

/-- Relabel a complete witnessing field, preserving every joint port value. -/
theorem supported_palette
    (order : Fin 5 ≃ P) (tangle : PortTangle V I P)
    (source target : Fin 5 → {colour : Color // colour ≠ 0})
    (permutation : Color ≃ Color) (zero : permutation 0 = 0)
    (agrees : ∀ i, (target i).val = permutation (source i).val)
    (supported : source ∈ supportInCoordinates order tangle) :
    target ∈ supportInCoordinates order tangle := by
  obtain ⟨field,proper,observed⟩ := supported
  refine ⟨relabelColoring tangle permutation field,
    relabelColoring_isProper tangle permutation zero field proper,?_⟩
  funext port
  change permutation (word field port) = (target (order.symm port)).val
  rw [congrFun observed port]
  exact (agrees (order.symm port)).symm

end
end FourColor.FivePortJointSupport
