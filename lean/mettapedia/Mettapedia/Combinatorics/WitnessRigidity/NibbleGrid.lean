import Mettapedia.Combinatorics.WitnessRigidity.NibbleSeparation

/-!
# Regular linear examples at every positive integer degree
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


namespace Grid

variable {d : ℕ} [NeZero d]

abbrev Word (k d : ℕ) := Fin k → Fin d

abbrev Line (k d : ℕ) [NeZero d] :=
  {z : Fin k × Word k d // z.2 z.1 = 0}

variable {x y : Word k d} {a b : Line k d} {i : Fin k}

def project (x : Word k d) (i : Fin k) : Line k d :=
  ⟨(i,Function.update x i 0),by simp⟩

def axes (x : Word k d) := univ.image (project x)

def through (a : Line k d) (j : Fin d) : Word k d :=
  Function.update a.val.2 a.val.1 j

theorem project_inj (x : Word k d) : Function.Injective (project x) :=
  fun _ _ h => congrArg (fun L => L.val.1) h

theorem through_inj (a : Line k d) : Function.Injective (through a) := by
  intro i j h
  simpa [through] using congrFun h a.val.1

theorem axes_card (x : Word k d) : (axes x).card = k := by
  rw [axes,card_image_of_injective _ (project_inj x),card_univ,Fintype.card_fin]

theorem axes_mem : a ∈ axes x ↔ project x a.val.1 = a := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rfl
  intro h
  exact mem_image.mpr ⟨_,mem_univ _,h⟩

theorem through_project (x : Word k d) (i : Fin k) :
    through (project x i) (x i) = x := by simp [through,project]

theorem project_through (a : Line k d) (j : Fin d) :
    project (through a j) a.val.1 = a := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  change Function.update (Function.update a.val.2 a.val.1 j) a.val.1 0 = a.val.2
  rw [Function.update_idem]
  funext i
  by_cases h : i = a.val.1
  · rw [h,Function.update_self]
    exact a.property.symm
  exact Function.update_of_ne h _ _

theorem axes_star (a : Line k d) : star axes a = univ.image (through a) := by
  ext x
  rw [star_mem,axes_mem,mem_image]
  constructor
  · intro h
    refine ⟨x a.val.1,mem_univ _,?_⟩
    exact (congrArg (fun L => through L (x a.val.1)) h).symm.trans (through_project x _)
  rintro ⟨j,_,rfl⟩
  exact project_through a j

end Grid

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
