import Mettapedia.Combinatorics.WitnessRigidity.KernelLiftRecoverable

/-!
# The finite alphabet of the least observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.KernelLift
open Finset JointTest LinearBudget
open scoped Classical

variable {I J X Y : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

noncomputable section

variable {A B D E T U V : Type*}
variable {α : X → A} {β : Y → B} {u : X → D} {v : Y → E} {F : T → X × Y → ℝ}
variable {a : U → X → ℝ} {b : V → Y → ℝ} {p : X → ℝ} {q : Y → ℝ}

abbrev Alphabet (α : X → A) := ↥(univ.image α)

def code (α : X → A) (x : X) : Alphabet α :=
  ⟨α x,mem_image_of_mem α (mem_univ _)⟩

theorem alphabet_card (α : X → A) : Fintype.card (Alphabet α) = width α :=
  Fintype.card_coe _

theorem decode (α : X → A) : Refines (code α) α :=
  fun _ _ he => congrArg Subtype.val he

theorem encode (α : X → A) : Refines α (code α) :=
  fun _ _ he => Subtype.ext he

theorem code_split (hl : Law p) (hp : Full p) (α : X → A) :
    ∃ P r, Split p (code α) P r := by
  refine ⟨_,_,split hl rfl ?_⟩
  intro i
  obtain ⟨x,_,hx⟩ := mem_image.mp i.property
  have he : code α x = i := Subtype.ext hx
  rw [weight]
  apply sum_pos'
  · intro j _
    split <;> first | exact (hp _).le | exact le_rfl
  · exact ⟨x,mem_univ _,by simpa [he] using hp x⟩

theorem attainable [Nonempty X] [Nonempty Y] :
    Design p q u v F a b (code (first u F)) (code (second v F)) ↔
      (∀ i, Balanced p (first u F) (a i)) ∧ ∀ j, Balanced q (second v F) (b j) := by
  rw [design_iff]
  constructor
  · exact fun ⟨hx,hy,hl,hr⟩ =>
      ⟨fun i => (hl i).coarsen hx,fun j => (hr j).coarsen hy⟩
  · exact fun ⟨hl,hr⟩ => ⟨decode _,decode _,fun i => (hl i).coarsen (encode _),
      fun j => (hr j).coarsen (encode _)⟩

theorem exact_widths [Nonempty X] [Nonempty Y] (h : Design p q u v F a b α β) :
    Design p q u v F a b (code (first u F)) (code (second v F)) ∧
    Fintype.card (Alphabet (first u F)) ≤ width α ∧
    Fintype.card (Alphabet (second v F)) ≤ width β := by
  rw [attainable,alphabet_card,alphabet_card]
  exact ⟨(design_iff.mp h.minimum).2.2,h.widths⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.KernelLift
