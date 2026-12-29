import Mettapedia.Combinatorics.WitnessRigidity.PercentObservation

/-!
# Universal splicing is a distinction condition
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset CrossRead SkipLaw
open scoped Classical

noncomputable section

variable {I C : Type*} {X : I → Type*} {M : (∀ i, X i) → I → C}
variable {x y : ∀ i, X i} {p q : ∀ i, C → X i}

/-- A mask tells each site which source it reads. Its dependence on the
word being assembled makes the specification simultaneous. -/
def FitsMask (M : (∀ i, X i) → I → C) (x : ∀ i, X i) (p : ∀ i, C → X i) :=
  ∀ i, p i (M x i) = x i

/-- Two distinct words disagree somewhere that consults the same source. -/
def Separated (M : (∀ i, X i) → I → C) :=
  ∀ x y, x ≠ y → ∃ i, x i ≠ y i ∧ M x i = M y i

def Resolves (M : (∀ i, X i) → I → C) := ∀ p, ∃! x, FitsMask M x p

theorem Separated.unique (h : Separated M) (hx : FitsMask M x p) (hy : FitsMask M y p) :
    x = y := by
  by_contra hn
  obtain ⟨i,hi,he⟩ := h _ _ hn
  exact hi ((hx i).symm.trans (he.symm ▸ hy i))

theorem Resolves.separated (h : Resolves M) : Separated M := by
  intro x y hn
  by_contra hh
  push Not at hh
  let p := fun i c => if c = M x i then x i else y i
  have hx : FitsMask M x p := by simp [FitsMask,p]
  have hy : FitsMask M y p := by
    intro i
    by_cases he : x i = y i
    · simp [p,he]
    · simp [p,Ne.symm (hh i he)]
  exact hn ((h p).unique hx hy)

/-- At each site swap the source requested by the pivot word with
the pivot itself. -/
def route (M : (∀ i, X i) → I → C) (b : C) (p : ∀ i, C → X i) :=
  fun i c => p i (Equiv.swap b (M (fun j => p j b) i) c)

theorem route_fits (M : (∀ i, X i) → I → C) (b : C) (p : ∀ i, C → X i) :
    FitsMask M (fun j => p j b) (route M b p) := by
  intro i
  simp [route]

theorem Separated.injective (h : Separated M) (b : C) : Function.Injective (route M b) := by
  intro p q he
  have hx := route_fits M b p
  rw [he] at hx
  have hh := h.unique hx (route_fits M b q)
  funext i c
  have hf := congrFun (congrFun he i) (Equiv.swap b (M (fun j => q j b) i) c)
  simp only [route,hh,Equiv.swap_apply_self] at hf
  exact hf

variable [Fintype I] [Fintype C] [∀ i, Fintype (X i)]

theorem Separated.resolves [Nonempty C] (h : Separated M) : Resolves M := by
  intro p
  obtain ⟨b⟩ := ‹Nonempty C›
  obtain ⟨q,rfl⟩ := (Finite.surjective_of_injective (h.injective b)) p
  exact ⟨_,route_fits M b q,fun _ hy => h.unique hy (route_fits M b q)⟩

theorem resolves_iff [Nonempty C] : Resolves M ↔ Separated M :=
  ⟨Resolves.separated,Separated.resolves⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
