import Mettapedia.Combinatorics.WitnessRigidity.AddressMixCode

/-!
# Only the high address bits depend on the chosen index
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {X : Type} [AddCommGroup X] [Module 𝔽 X] {R : Finset X}

abbrev Slice {X : Type} (R : Finset X) := (↥R → 𝔽 × 𝔽) × X

def project (R : Finset X) : Batch X →ₗ[𝔽] Slice R where
  toFun t := (fun i => t.1 i.val,t.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem onto_project (R : Finset X) : Function.Surjective (project R) := by
  rintro ⟨t,z⟩
  refine ⟨(fun i => if h : i ∈ R then t ⟨i,h⟩ else 0,z),Prod.ext ?_ rfl⟩
  funext i
  exact dite_eq_left i.property

theorem agree {a b : Batch X} (hr : R.Nonempty)
    (h : ∀ i ∈ R, lookup a i = lookup b i) : project R a = project R b := by
  apply Prod.ext
  · funext i
    have hh := h i.val i.property
    simp only [lookup,Prod.mk.injEq] at hh
    exact Prod.ext hh.1 hh.2.1
  obtain ⟨i,hi⟩ := hr
  have hh := h i hi
  simp only [lookup,Prod.mk.injEq] at hh
  exact hh.2.2

omit [Module 𝔽 X] in
theorem lookup_sum (a b : Batch X) (i : X) :
    lookup (a+b) i = lookup a i + lookup b i := rfl

variable [Fintype X]

omit [AddCommGroup X] [Module 𝔽 X] in
theorem slice_card (R : Finset X) : Fintype.card (Slice R) = 4^R.card * Fintype.card X := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_prod,Fintype.card_coe]
  rw [show Fintype.card 𝔽 = 2 from ZMod.card _]

omit [AddCommGroup X] [Module 𝔽 X] in
theorem batch_card (X : Type) [Fintype X] :
    Fintype.card (Batch X) = 4^Fintype.card X * Fintype.card X := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_prod]
  rw [show Fintype.card 𝔽 = 2 from ZMod.card _]

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
