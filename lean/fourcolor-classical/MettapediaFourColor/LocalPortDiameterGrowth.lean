import MettapediaFourColor.LocalPortDiameterToggle

/-!
# Two successors and a recoverable predecessor
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

namespace Diameter
open Vertex
attribute [local instance] Classical.propDecidable

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k l : Fin 6}

namespace Growth

variable {X : Type} {P : X → Prop} {A : Fin 3 → X → Prop} {f : Fin 3 → X → X}
  {x y : X} {n : ℕ}

def Double (A : Fin 3 → X → Prop) (x : X) :=
  ∃ i j, i ≠ j ∧ A i x ∧ A j x

/-- Each action is used only while its particular link is absent. -/
inductive Trace (A : Fin 3 → X → Prop) (f : Fin 3 → X → X) (x : X) : ℕ → X → Prop
  | start : Trace A f x 0 x
  | next {n : ℕ} {y : X} (t : Trace A f x n y) (i : Fin 3) (free : ¬A i y) :
      Trace A f x (n + 1) (f i y)

theorem choices (h : ¬Double A x) :
    ∃ c : Bool → Fin 3, Function.Injective c ∧ ∀ u, ¬A (c u) x := by
  have two (i j : Fin 3) (ne : i ≠ j) (u : ¬A i x) (v : ¬A j x) :
      ∃ c : Bool → Fin 3, Function.Injective c ∧ ∀ k, ¬A (c k) x := by
    refine ⟨fun b => if b then i else j,?_,?_⟩
    · intro a b eq
      cases a <;> cases b <;> simp_all
    intro b
    cases b
    · exact v
    exact u
  by_cases a : A 0 x
  · exact two 1 2 (by decide) (fun b => h ⟨0,1,by decide,a,b⟩)
      (fun b => h ⟨0,2,by decide,a,b⟩)
  by_cases b : A 1 x
  · exact two 0 2 (by decide) a (fun c => h ⟨1,2,by decide,b,c⟩)
  exact two 0 1 (by decide) a b

variable (m : ∀ i, Toggle P (A i) (f i))
include m

theorem stays (start : P x) (r : Trace A f x n y) : P y := by
  induction r with
  | start => exact start
  | next _ i _ ih => exact ((m i).act _ ih).1

theorem recover (a : P x) (b : P y) {i j : Fin 3} (u : ¬A i x) (v : ¬A j y)
    (miss : ¬Double A (f i x)) (e : f i x = f j y) : x = y ∧ i = j := by
  obtain ⟨_,l,r⟩ := (m i).act _ a
  obtain ⟨_,t,w⟩ := (m j).act _ b
  have yes : A j (f i x) := e.symm ▸ (t.mpr v)
  have ij : i = j := Classical.byContradiction fun ne => miss ⟨i,j,ne,l.mpr u,yes⟩
  subst j
  exact ⟨r.symm.trans ((congrArg (f i) e).trans w),rfl⟩

end Growth

end Diameter
end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
