import Mettapedia.Combinatorics.WitnessRigidity.SpliceWeight

/-!
# Existence of a splice for each pool forces uniqueness
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset
open scoped Classical BigOperators

noncomputable section


variable {I C : Type*} {X : I → Type*} {M : (∀ i, X i) → I → C}
variable {x y : ∀ i, X i} {p q : ∀ i, C → X i}

/-- The mask covers all pools if a self-consistent word always exists. -/
def Covers (M : (∀ i, X i) → I → C) := ∀ p, ∃ x, FitsMask M x p

def undo (M : (∀ i, X i) → I → C) (b : C) (x : ∀ i, X i) (p : ∀ i, C → X i) :=
  fun i c => p i (Equiv.swap b (M x i) c)

theorem undo_word (h : FitsMask M x p) (b : C) :
    (fun i => undo M b x p i b) = x := by
  funext i
  simp [undo,h i]

theorem route_undo (h : FitsMask M x p) (b : C) : route M b (undo M b x p) = p := by
  funext i c
  unfold route
  rw [undo_word h]
  simp [undo]

theorem Covers.surjective (h : Covers M) (b : C) : Function.Surjective (route M b) := by
  intro p
  obtain ⟨x,hx⟩ := h p
  exact ⟨_,route_undo hx b⟩

variable [Fintype I] [Fintype C] [∀ i, Fintype (X i)] [Nonempty C]

theorem Covers.resolves (h : Covers M) : Resolves M := by
  obtain ⟨b⟩ := ‹Nonempty C›
  have hi := Finite.injective_iff_surjective.mpr (h.surjective b)
  intro p
  obtain ⟨x,hx⟩ := h p
  refine ⟨x,hx,fun y hy => ?_⟩
  have he := hi ((route_undo hy b).trans (route_undo hx b).symm)
  have hu := undo_word hy b
  rw [he,undo_word hx b] at hu
  exact hu.symm

theorem covers_iff : Covers M ↔ Separated M :=
  ⟨fun h => h.resolves.separated,fun h p => (h.resolves p).exists⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
