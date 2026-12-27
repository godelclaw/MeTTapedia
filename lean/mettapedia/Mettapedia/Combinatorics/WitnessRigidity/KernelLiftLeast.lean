import Mettapedia.Combinatorics.WitnessRigidity.KernelLiftBalance

/-!
# The least pair of observations preserving interaction prices and balancing hidden tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.KernelLift
open Finset JointTest LinearBudget
open scoped Classical

variable {I J X Y : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

noncomputable section

variable {A B D E T U V : Type*}
variable {α : X → A} {β : Y → B} {u : X → D} {v : Y → E} {F : T → X × Y → ℝ}
variable {a : U → X → ℝ} {b : V → Y → ℝ} {p : X → ℝ} {q : Y → ℝ}

def first (u : X → D) (F : T → X × Y → ℝ) (x : X) := (u x,rowsOf F x)
def second (v : Y → E) (F : T → X × Y → ℝ) (y : Y) := (v y,colsOf F y)

def Design (p : X → ℝ) (q : Y → ℝ) (u : X → D) (v : Y → E) (F : T → X × Y → ℝ)
    (a : U → X → ℝ) (b : V → Y → ℝ) (α : X → A) (β : Y → B) :=
  Refines α u ∧ Refines β v ∧ (∀ t, Visible α β (F t)) ∧
  (∀ i, Balanced p α (a i)) ∧ ∀ j, Balanced q β (b j)

theorem design_iff [Nonempty X] [Nonempty Y] :
    Design p q u v F a b α β ↔ Refines α (first u F) ∧ Refines β (second v F) ∧
      (∀ i, Balanced p α (a i)) ∧ ∀ j, Balanced q β (b j) := by
  rw [Design,profiles]
  refine ⟨?_,?_⟩
  · rintro ⟨hu,hv,⟨hx,hy⟩,ha,hb⟩
    exact ⟨fun x y h => Prod.ext (hu x y h) (hx x y h),
      fun x y h => Prod.ext (hv x y h) (hy x y h),ha,hb⟩
  · rintro ⟨hx,hy,ha,hb⟩
    exact ⟨fun x y h => congrArg Prod.fst (hx x y h),fun x y h => congrArg Prod.fst (hy x y h),
      ⟨fun x y h => congrArg Prod.snd (hx x y h),fun x y h => congrArg Prod.snd (hy x y h)⟩,ha,hb⟩

/-- If any observations work, the canonical ones work. -/
theorem Design.minimum [Nonempty X] [Nonempty Y] (h : Design p q u v F a b α β) :
    Design p q u v F a b (first u F) (second v F) := by
  obtain ⟨hx,hy,ha,hb⟩ := design_iff.mp h
  exact design_iff.mpr ⟨fun _ _ h => h,fun _ _ h => h,fun i => (ha i).coarsen hx,
    fun j => (hb j).coarsen hy⟩

def width (u : X → D) := (univ.image u).card

theorem Refines.width (h : Refines α u) : width u ≤ width α := by
  by_cases hn : Nonempty X
  · let r := Function.invFun α
    have hh : u = (u ∘ r) ∘ α := by
      funext x
      exact h x _ (Function.invFun_eq (f := α) ⟨x,rfl⟩).symm
    unfold KernelLift.width
    conv => lhs;rw [hh,← image_image]
    exact card_image_le
  · have : IsEmpty X := not_nonempty_iff.mp hn
    simp [KernelLift.width]

theorem Design.widths [Nonempty X] [Nonempty Y] (h : Design p q u v F a b α β) :
    width (first u F) ≤ width α ∧ width (second v F) ≤ width β :=
  ⟨(design_iff.mp h).1.width,(design_iff.mp h).2.1.width⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.KernelLift
