import Mettapedia.Combinatorics.WitnessRigidity.KernelLiftSort

/-!
# The least observations determining every interaction in a family
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.KernelLift
open Finset JointTest LinearBudget
open scoped Classical

variable {I J X Y : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

noncomputable section

variable {A B D E T : Type*} {α : A → D} {β : B → E} {F : T → A × B → ℝ}

def Refines (α : A → D) (u : A → T) :=
  ∀ x y, α x = α y → u x = u y

def rowsOf (F : T → A × B → ℝ) (x : A) (t : T) (y v : B) :=
  F t (x,y) - F t (x,v)

def colsOf (F : T → A × B → ℝ) (y : B) (t : T) (x u : A) :=
  F t (x,y) - F t (u,y)

theorem Refines.comp {u : A → T} {v : A → E} (h : Refines α u) (k : Refines u v) :
    Refines α v :=
  fun _ _ he => k _ _ (h _ _ he)

/-- A real-valued table constant on the observed classes descends.
Empty observed classes can be assigned arbitrary prices. -/
theorem descend {h : A × B → ℝ}
    (he : ∀ x y u v, α x = α u → β y = β v → h (x,y) = h (u,v)) :
    ∃ g : D × E → ℝ, ∀ x y, h (x,y) = g (α x,β y) := by
  let L (w : D × E) := ∃ z : A × B, α z.1 = w.1 ∧ β z.2 = w.2
  refine ⟨fun w => if hl : L w then h (Classical.choose hl) else 0,?_⟩
  intro x y
  have hl : L (α x,β y) := ⟨(x,y),rfl,rfl⟩
  simp only [dite_eq_left hl]
  obtain ⟨hx,hy⟩ := Classical.choose_spec hl
  exact he _ _ _ _ hx.symm hy.symm

theorem profiles [Nonempty A] [Nonempty B] :
    (∀ t, Visible α β (F t)) ↔ Refines α (rowsOf F) ∧ Refines β (colsOf F) := by
  constructor
  · intro h
    constructor
    · intro x u hx
      funext t y v
      obtain ⟨g,a,b,hg⟩ := h t
      simp only [rowsOf,hg,hx]
      ring
    · intro y v hy
      funext t x u
      obtain ⟨g,a,b,hg⟩ := h t
      simp only [colsOf,hg,hy]
      ring
  rintro ⟨hx,hy⟩ t
  let a := Classical.arbitrary A
  let b := Classical.arbitrary B
  let h (z : A × B) := F t z - F t (z.1,b) - F t (a,z.2)
  have he (x y u v) (ha : α x = α u) (hb : β y = β v) : h (x,y) = h (u,v) := by
    have h₀ := congrFun (congrFun (congrFun (hx _ _ ha) t) y) b
    have h₁ := congrFun (congrFun (congrFun (hy _ _ hb) t) u) a
    unfold h
    unfold rowsOf at h₀
    unfold colsOf at h₁
    linarith
  obtain ⟨g,hg⟩ := descend he
  refine ⟨g,fun x => F t (x,b),fun y => F t (a,y),fun x y => ?_⟩
  rw [← hg]
  unfold h
  ring

theorem least [Nonempty A] [Nonempty B] (F : T → A × B → ℝ) (t : T) :
    Visible (rowsOf F) (colsOf F) (F t) :=
  (profiles.mpr ⟨fun _ _ h => h,fun _ _ h => h⟩) t

end

end Mettapedia.Combinatorics.WitnessRigidity.KernelLift
