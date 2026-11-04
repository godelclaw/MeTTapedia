import MettapediaFourColor.FanHoleFaces

/-!
# Endpoint labels of a native fan filling

The hub is identified with the chosen boundary root. Every other vertex
keeps its label. Both endpoints of each face transposition have identical
projected labels, including the retained diagonals and the unchanged rim.
-/

namespace FourColor.FanHoleStar

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open EulerianSphere EulerianDartGeometry

noncomputable section

variable {n : ℕ} [NeZero n]

def sourceIndex (p : Position n) : Fin n :=
  if p.1 = 0 then 0 else if p.1 = 3 then p.2-1 else p.2

def LabelFacts (m : ℕ) [NeZero m] : Prop :=
  (∀ p : Position m, sourceIndex (faceSwap p) = sourceIndex p) ∧
  (∀ p : Position m,
    sourceIndex (reversePosition (faceSwap p)) = sourceIndex (reversePosition p))

private theorem fiveLabelFacts : LabelFacts 5 := by
  unfold LabelFacts
  decide +kernel
private theorem sixLabelFacts : LabelFacts 6 := by
  unfold LabelFacts
  decide +kernel

theorem labelFacts (allowed : n = 5 ∨ n = 6) : LabelFacts n := by
  rcases allowed with rfl | rfl
  · exact fiveLabelFacts
  · exact sixLabelFacts

attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D)

def Identified (v : V) : Prop := v = R.vertOf d ∨ v = neighbour (n := n) R d 0

def label (v : V) : V := if Identified (n := n) R d v then neighbour (n := n) R d 0 else v

@[simp] theorem label_hub : label (n := n) R d (R.vertOf d) = neighbour (n := n) R d 0 := by
  simp [label,Identified]

@[simp] theorem label_first :
    label (n := n) R d (neighbour (n := n) R d 0) = neighbour (n := n) R d 0 := by
  simp [label,Identified]

@[simp] theorem label_neighbour (i : Fin n) :
    label (n := n) R d (neighbour R d i) = neighbour R d i := by
  by_cases same : neighbour R d i = neighbour (n := n) R d 0
  · rw [same,label_first]
  · simp [label,Identified,neighbour_away R d i,same]

theorem label_eq_first_iff (v : V) :
    label (n := n) R d v = neighbour (n := n) R d 0 ↔ Identified (n := n) R d v := by
  by_cases h : Identified (n := n) R d v
  · simp [label,h]
  · have distinct : v ≠ neighbour (n := n) R d 0 := fun e => h (Or.inr e)
    simp [label,h,distinct]

theorem equal_labels {u v : V} (same : label (n := n) R d u = label (n := n) R d v) :
    u = v ∨ (Identified (n := n) R d u ∧ Identified (n := n) R d v) := by
  by_cases hu : Identified (n := n) R d u
  · have first := (label_eq_first_iff (n := n) R d u).mpr hu
    exact Or.inr ⟨hu,(label_eq_first_iff R d v).mp (same.symm.trans first)⟩
  · by_cases hv : Identified (n := n) R d v
    · have first := (label_eq_first_iff (n := n) R d v).mpr hv
      exact False.elim (hu ((label_eq_first_iff R d u).mp (same.trans first)))
    · exact Or.inl (by simpa only [label,ite_eq_right hu,ite_eq_right hv] using same)

variable (geometry : Geometry R) (arity : degree R (R.vertOf d) = n)
  (allowed : n = 5 ∨ n = 6)
  (boundary : Function.Injective (neighbour (n := n) R d))

include geometry arity allowed

theorem chart_projected_source (p : Position n) :
    label (n := n) R d (R.vertOf (chart R d p)) = neighbour R d (sourceIndex p) := by
  obtain ⟨a,i⟩ := p
  fin_cases a
  · change label (n := n) R d (R.vertOf (spoke R d i)) = neighbour R d 0
    rw [spoke_source,label_hub]
  · exact label_neighbour R d i
  · change label (n := n) R d (R.vertOf (R.rho (reverse R d i))) = _
    rw [R.vert_rho]
    exact label_neighbour R d i
  · change label (n := n) R d (R.vertOf (back R d i)) = _
    rw [back_source R d geometry arity allowed]
    exact label_neighbour R d (i-1)

theorem swap_chart_source (p : Position n) :
    label (n := n) R d (R.vertOf (chart R d (faceSwap p))) = label (n := n) R d (R.vertOf (chart R d p)) := by
  rw [chart_projected_source R d geometry arity allowed,
    chart_projected_source R d geometry arity allowed,(labelFacts allowed).1]

theorem swap_chart_target (p : Position n) :
    label (n := n) R d (R.vertOf (R.alpha (chart R d (faceSwap p)))) =
      label (n := n) R d (R.vertOf (R.alpha (chart R d p))) := by
  rw [alpha_chart,alpha_chart,chart_projected_source R d geometry arity allowed,
    chart_projected_source R d geometry arity allowed,(labelFacts allowed).2]

theorem swap_source (x : R.D) :
    label (n := n) R d (R.vertOf (surgerySwap R d geometry arity allowed boundary x)) =
      label (n := n) R d (R.vertOf x) := by
  by_cases hit : x ∈ Set.range (chart (n := n) R d)
  · obtain ⟨p,rfl⟩ := hit
    rw [surgerySwap_chart,swap_chart_source R d geometry arity allowed]
  · rw [show surgerySwap R d geometry arity allowed boundary x = x from
      Perm.viaEmbedding_apply_of_notMem _ _ _ hit]

theorem swap_target (x : R.D) :
    label (n := n) R d (R.vertOf (R.alpha (surgerySwap R d geometry arity allowed boundary x))) =
      label (n := n) R d (R.vertOf (R.alpha x)) := by
  by_cases hit : x ∈ Set.range (chart (n := n) R d)
  · obtain ⟨p,rfl⟩ := hit
    rw [surgerySwap_chart,swap_chart_target R d geometry arity allowed]
  · rw [show surgerySwap R d geometry arity allowed boundary x = x from
      Perm.viaEmbedding_apply_of_notMem _ _ _ hit]

theorem rotation_label (x : {x : R.D // keep (n := n) R d x}) :
    label (n := n) R d (R.vertOf (rotationPerm R d geometry arity allowed boundary x).val) =
      label (n := n) R d (R.vertOf x.val) := by
  change label (n := n) R d (R.vertOf
    (surgerySwap R d geometry arity allowed boundary
      (R.phi (surgerySwap R d geometry arity allowed boundary (R.alpha x.val))))) = _
  rw [swap_source]
  change label (n := n) R d (R.vertOf (R.rho
    (R.alpha (surgerySwap R d geometry arity allowed boundary (R.alpha x.val))))) = _
  rw [R.vert_rho,swap_target,R.alpha_involutive]

end
end FourColor.FanHoleStar
