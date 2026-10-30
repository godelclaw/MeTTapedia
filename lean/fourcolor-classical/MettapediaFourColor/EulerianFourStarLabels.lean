import MettapediaFourColor.EulerianFourStarFaces

/-!
# Actual vertex labels of the four-valent fold

The hub and a distinct nonadjacent opposite pair receive one label. Every
other vertex keeps its original label. Both ends of each exchanged dart
have the same quotient labels before and after the face transposition.
This is the endpoint interpretation of the surgery, independent of colours.
-/

namespace FourColor.EulerianFourStar

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianDartGeometry

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D)

/-- The guard concerns the actual old graph, not a favourable colouring. -/
structure LegalPair : Prop where
  distinct : neighbour R d 0 ≠ neighbour R d 2
  nonadjacent : ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) (neighbour R d 2)

def Identified (v : V) : Prop := v = R.vertOf d ∨ v = neighbour R d 0 ∨ v = neighbour R d 2

def label (v : V) : V := if Identified R d v then neighbour R d 0 else v

@[simp] theorem label_hub : label R d (R.vertOf d) = neighbour R d 0 := by
  simp [label,Identified]

@[simp] theorem label_first : label R d (neighbour R d 0) = neighbour R d 0 := by
  simp [label,Identified]

@[simp] theorem label_third : label R d (neighbour R d 2) = neighbour R d 0 := by
  simp [label,Identified]

theorem label_eq_first_iff (v : V) : label R d v = neighbour R d 0 ↔ Identified R d v := by
  by_cases h : Identified R d v
  · simp [label,h]
  · have distinct : v ≠ neighbour R d 0 := fun e => h (Or.inr (Or.inl e))
    simp [label,h,distinct]

theorem equal_labels {u v : V} (same : label R d u = label R d v) :
    u = v ∨ (Identified R d u ∧ Identified R d v) := by
  by_cases hu : Identified R d u
  · have first : label R d u = neighbour R d 0 := (label_eq_first_iff R d u).mpr hu
    exact Or.inr ⟨hu,(label_eq_first_iff R d v).mp (same.symm.trans first)⟩
  · by_cases hv : Identified R d v
    · have first : label R d v = neighbour R d 0 := (label_eq_first_iff R d v).mpr hv
      exact False.elim (hu ((label_eq_first_iff R d u).mp (same.trans first)))
    · exact Or.inl (by simpa only [label,ite_eq_right hu,ite_eq_right hv] using same)

variable (geometry : Geometry R) (four : degree R (R.vertOf d) = 4)
  (minimum : ∀ v, 4 ≤ degree R v)

include geometry four

theorem swap_chart_source (p : Position) :
    label R d (R.vertOf (chart R d (faceSwap p))) = label R d (R.vertOf (chart R d p)) := by
  obtain ⟨a,i⟩ := p
  fin_cases a <;> fin_cases i <;>
    simp [faceSwap,Equiv.swap_apply_def,chart,spoke_source,R.vert_rho,back_source R d geometry four,
      rim,neighbour,reverse,label,Identified]
  all_goals rfl

theorem swap_chart_target (p : Position) :
    label R d (R.vertOf (R.alpha (chart R d (faceSwap p)))) =
      label R d (R.vertOf (R.alpha (chart R d p))) := by
  rw [alpha_chart,alpha_chart]
  obtain ⟨a,i⟩ := p
  fin_cases a <;> fin_cases i <;>
    simp [faceSwap,Equiv.swap_apply_def,chart,reversePosition,spoke_source,R.vert_rho,
      back_source R d geometry four,rim,neighbour,reverse,label,Identified]

theorem swap_source (x : R.D) :
    label R d (R.vertOf (surgerySwap R d geometry four minimum x)) = label R d (R.vertOf x) := by
  by_cases hit : x ∈ Set.range (chart R d)
  · obtain ⟨p,rfl⟩ := hit
    rw [surgerySwap_chart,swap_chart_source R d geometry four]
  · rw [show surgerySwap R d geometry four minimum x = x from
      Perm.viaEmbedding_apply_of_notMem _ _ _ hit]

theorem swap_target (x : R.D) :
    label R d (R.vertOf (R.alpha (surgerySwap R d geometry four minimum x))) =
      label R d (R.vertOf (R.alpha x)) := by
  by_cases hit : x ∈ Set.range (chart R d)
  · obtain ⟨p,rfl⟩ := hit
    rw [surgerySwap_chart,swap_chart_target R d geometry four]
  · rw [show surgerySwap R d geometry four minimum x = x from
      Perm.viaEmbedding_apply_of_notMem _ _ _ hit]

theorem rotation_label (x : {x : R.D // keep R d x}) :
    label R d (R.vertOf (rotationPerm R d geometry four minimum x).val) = label R d (R.vertOf x.val) := by
  change label R d (R.vertOf
    (surgerySwap R d geometry four minimum
      (R.phi (surgerySwap R d geometry four minimum (R.alpha x.val))))) = _
  rw [swap_source]
  change label R d (R.vertOf (R.rho
    (R.alpha (surgerySwap R d geometry four minimum (R.alpha x.val))))) = _
  rw [R.vert_rho,swap_target,R.alpha_involutive]

end
end FourColor.EulerianFourStar
