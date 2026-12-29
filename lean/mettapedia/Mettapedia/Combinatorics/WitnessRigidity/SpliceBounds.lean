import Mettapedia.Combinatorics.WitnessRigidity.SpliceTransport

/-!
# Two-sided bounds on adaptive products from coordinatewise majorization
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset
open scoped Classical BigOperators

noncomputable section


variable {K : Type*} [CommRing K] [PartialOrder K] [IsOrderedRing K]
variable {T : Type*} [Fintype T]

omit [IsOrderedRing K] in
theorem Majorizes.total {u v : T → K} (h : Majorizes u v) : ∑ x, u x = ∑ x, v x := by
  obtain ⟨D,h⟩ := h
  simp_rw [← h.apply]
  rw [sum_comm]
  simp [← sum_mul,h.column]

theorem Majorizes.relabel (u : T → K) (e : T ≃ T) : Majorizes u (u ∘ e) := by
  refine ⟨fun x y => if y = e x then 1 else 0,?_,?_,?_,?_⟩
  · intro x y
    split <;> simp
  · simp
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    simp
  simp


variable {I C : Type*} {X : I → Type*} {M : (∀ i, X i) → I → C}
variable {x y : ∀ i, X i} {p q : ∀ i, C → X i}

variable [Fintype I] [Fintype C] [∀ i, Fintype (X i)]

variable {u : ∀ i, C → X i → K} {v : ∀ i, X i → K}

omit [Fintype I] [∀ i, Fintype (X i)] in
theorem fixed_resolves : Resolves (fun (_ : ∀ i, X i) (_ : I) => ()) := by
  exact fun p => ⟨fun i => p i (),fun _ => rfl,fun _ h => funext (fun i => (h i).symm)⟩

omit [∀ i, Fintype (X i)] [PartialOrder K] [IsOrderedRing K] in
theorem fixed_picked (v : ∀ i, X i → K) :
    picked (fun (_ : ∀ i, X i) (_ : I) => ()) (fun i _ => v i) =
      fun x : ∀ i, X i => ∏ i, v i (x i) := rfl

theorem Resolves.upper (h : Resolves M) (hu : ∀ i c, Majorizes (v i) (u i c)) :
    Majorizes (fun x : ∀ i, X i => ∏ i, v i (x i)) (picked M u) := by
  rw [← fixed_picked]
  exact majorizes_splice fixed_resolves h (fun i c _ => hu i c)

theorem Resolves.lower [Nonempty C] (h : Resolves M) (hu : ∀ i c, Majorizes (u i c) (v i)) :
    Majorizes (picked M u) (fun x : ∀ i, X i => ∏ i, v i (x i)) := by
  rw [← fixed_picked]
  exact majorizes_splice h fixed_resolves (fun i _ c => hu i c)

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
