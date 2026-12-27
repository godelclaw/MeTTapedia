import Mettapedia.Combinatorics.WitnessRigidity.KernelLiftDecompose

/-!
# Sorting only what the observation records
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.KernelLift
open Finset JointTest LinearBudget
open scoped Classical

variable {I J X Y : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

noncomputable section

universe u
variable {U V : Type u} [LinearOrder U] [LinearOrder V] [Fintype U] [Fintype V]
variable {P : U → ℝ} {Q : V → ℝ} {w : U × V → ℝ}
variable {p : X → ℝ} {q : Y → ℝ} {f : X × Y → ℝ}
variable {r : U → X → ℝ} {s : V → Y → ℝ}
variable {K : U × V → X × Y → ℝ}
variable {α : X → U} {β : Y → V}

def Feasible (p : X → ℝ) (q : Y → ℝ) (f : X × Y → ℝ) :=
  ∃ π, Joint p q π ∧ mean π f ≤ 0

def Through (p : X → ℝ) (q : Y → ℝ) (α : X → U) (β : Y → V)
    (K : U × V → X × Y → ℝ) (f : X × Y → ℝ) :=
  Keeps p q α β K f ∧ ThreePoint.Test (pull K f)

theorem Through.serves (ha : Split p α P r) (hb : Split q β Q s)
    (hw : Joint P Q w) (ho : SortedBudget.Ordered w)
    (hf : Through p q α β K f) (he : Feasible p q f) :
    mean (push K w) f ≤ 0 := by
  obtain ⟨π,hπ,hi⟩ := he
  have hh := hf.1 hπ hi
  rw [roundTrip,integrate] at hh
  rw [integrate]
  exact SortedBudget.sorted_iff.mp (ThreePoint.pair_iff.mpr hf.2)
    (coarse ha hb hπ) hw ho hh

theorem service (ha : Split p α P r) (hb : Split q β Q s) (hk : Local r s K) :
    ∃ π, Joint p q π ∧ SortedBudget.Ordered (push (record α β) π) ∧
      ∀ f, Through p q α β K f → (Feasible p q f ↔ mean π f ≤ 0) := by
  obtain ⟨w,hw,ho⟩ := SortedBudget.exists_ordered ha.law hb.law
  have hj := fine ha hb hk hw
  refine ⟨_,hj,by rwa [section_law ha hb hk],fun _ hf => ?_⟩
  exact ⟨hf.serves ha hb hw ho,fun he => ⟨_,hj,he⟩⟩

theorem Through.zero
    (hz : pull K f = 0) : Through p q α β K f := by
  constructor
  · intro π _ _
    rw [roundTrip,integrate,hz]
    simp [mean]
  · simp [hz,ThreePoint.Test]

theorem Through.visible (ha : Split p α P r) (hb : Split q β Q s) (hk : Local r s K)
    (hf : Visible α β f) (hs : ThreePoint.Test (pull K f)) : Through p q α β K f :=
  ⟨hf.keeps ha hb hk,hs⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.KernelLift
