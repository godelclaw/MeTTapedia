import Mettapedia.Combinatorics.WitnessRigidity.LinearBudgetContact
import Mettapedia.Combinatorics.WitnessRigidity.QuantileExistence

/-!
# All passing thresholds carried by a family of permitted output supports
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SortedBudget
open Finset JointTest LinearBudget
open scoped Classical

variable {I : Type*}
noncomputable section

universe u
variable {X Y : Type u} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π ρ : X × Y → ℝ}
variable {f : X × Y → ℝ} {T : X × Y → Prop}

def Fits (K : (X × Y → Prop) → Prop) (f : X × Y → ℝ) :=
  ∀ T, K T → Prices T f

def TransfersTo (K : (X × Y → Prop) → Prop) (f : X × Y → ℝ) :=
  ∀ ⦃p q π ρ⦄, Joint p q π → Joint p q ρ →
    (∃ T, K T ∧ ∀ z, 0 < ρ z → T z) → mean π f ≤ 0 → mean ρ f ≤ 0

variable {K : (X × Y → Prop) → Prop}

theorem exact_criterion : TransfersTo K f ↔ Fits K f := by
  constructor
  · intro h T ht
    apply passes_iff.mp
    exact fun _ _ _ _ hπ hρ hs => h hπ hρ ⟨T,ht,hs⟩
  · rintro h _ _ _ _ hπ hρ ⟨T,ht,hs⟩
    exact passes_iff.mpr (h T ht) hπ hρ hs

theorem simultaneous {F : I → X × Y → ℝ}
    (hρ : Joint p q ρ) (hs : ∃ T, K T ∧ ∀ z, 0 < ρ z → T z)
    (hf : ∀ i, Fits K (F i)) :
    (∀ i, ∃ π, Joint p q π ∧ mean π (F i) ≤ 0) ↔ ∀ i, mean ρ (F i) ≤ 0 := by
  constructor
  · intro h i
    obtain ⟨_,hπ,hh⟩ := h i
    exact exact_criterion.mpr (hf i) hπ hρ hs hh
  · exact fun h i => ⟨ρ,hρ,h i⟩

def Chain [LinearOrder X] [LinearOrder Y] (T : X × Y → Prop) :=
  ∀ z, T z → ∀ w, T w → z ≤ w ∨ w ≤ z

def Ordered [LinearOrder X] [LinearOrder Y] (ρ : X × Y → ℝ) :=
  Chain (fun z => 0 < ρ z)

omit [Fintype X] [Fintype Y] in
theorem Ordered.meets [LinearOrder X] [LinearOrder Y] (h : Ordered ρ) :
    ∃ T, Chain T ∧ ∀ z, 0 < ρ z → T z := ⟨_,h,fun _ hz => hz⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SortedBudget
