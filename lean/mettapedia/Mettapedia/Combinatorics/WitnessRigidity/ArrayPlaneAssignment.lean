import Mettapedia.Combinatorics.WitnessRigidity.ArrayPlaneTuples

/-!
# Balancing both directions and point loads for line columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
open Finset Nibble Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}

variable {d s m q w u' : ℕ} {α β γ : ℝ}


variable {i j : Fin d} {x y : Pt s} {a b : Line s d}

variable [NeZero s]


variable {I J : Type} [Fintype I] [Fintype J]


omit [NeZero s] [Fintype J] in
theorem assigned (f : I ↪ J × Fin w) (A : Finset J) :
    (univ.filter (fun i => (f i).1 ∈ A)).card ≤ A.card*w := by
  have hh : (univ.filter (fun i => (f i).1 ∈ A)).image f ⊆ A ×ˢ univ := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨(mem_filter.mp hi).2,mem_univ _⟩
  simpa only [card_image_of_injective _ f.injective,card_product,card_univ,
    Fintype.card_fin] using card_le_card hh

structure EvenLines (f : I → Line s d) (w : ℕ) : Prop where
  point : ∀ x : Pt s, (univ.filter (fun i => f i ∈ trace d x)).card ≤ d*w
  direction : ∀ u : Fin d, (univ.filter (fun i => (f i).1 = u)).card ≤ s*w

theorem assign (hc : Fintype.card I ≤ d*s*w) : ∃ f : I → Line s d, EvenLines f w := by
  have hh : Fintype.card I ≤ Fintype.card (Line s d × Fin w) := by
    rwa [Fintype.card_prod,line_card,Fintype.card_fin]
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hh
  refine ⟨fun i => (f i).1,fun x => ?_,fun u => ?_⟩
  · have hh := assigned f (trace d x)
    rw [trace_card] at hh
    exact le_trans different_decisions hh
  let T := ({u} : Finset (Fin d)) ×ˢ (univ : Finset (ZMod s))
  have ht : T.card = s := by simp [T,ZMod.card]
  have he := assigned f T
  rw [ht] at he
  apply le_trans _ he
  apply card_le_card
  intro i hi
  simp at hi
  simp [T]
  exact ⟨(f i).1.2,Prod.ext hi.symm rfl⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
