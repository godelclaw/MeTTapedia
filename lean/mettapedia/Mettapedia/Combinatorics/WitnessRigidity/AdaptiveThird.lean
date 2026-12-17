import Mettapedia.Combinatorics.WitnessRigidity.PairReadGap

/-!
# Affine probes from a separating family

On two distinct messages at most a third of the permitted forms
collide. Translation by a separating form gives three disjoint copies
of the collision set.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Adaptive

open Observation

variable {Y : Type*} {D : Submodule F (Y → F)} {x y : Y}

def Separates (D : Submodule F (Y → F)) := ∀ x y, x ≠ y → ∃ f : D, f.val x ≠ f.val y

theorem third [Fintype D] (h : Separates D) (ne : x ≠ y) :
    3 * #{f : D | f.val x = f.val y} ≤ Fintype.card D := by
  obtain ⟨u,n⟩ := h x y ne
  let C := univ.filter (fun f : D => f.val x = f.val y)
  let shift (p : F × C) := p.2.val + p.1 • u
  have inj : Function.Injective shift := by
    rintro ⟨a,f⟩ ⟨b,g⟩ e
    have same (z) : f.val.val z + a*u.val z = g.val.val z + b*u.val z :=
      congrArg (fun w : D => w.val z) e
    have s := same x
    rw [(mem_filter.mp f.property).2,(mem_filter.mp g.property).2] at s
    have t : a = b := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (a-b)*(u.val x-u.val y) = 0 by
        linear_combination s - same y)).resolve_right
      exact sub_ne_zero.mpr n
    subst b
    change f.val + a • u = g.val + a • u at e
    exact Prod.ext rfl (Subtype.ext (add_right_cancel e))
  have p := Fintype.card_le_of_injective shift inj
  rwa [Fintype.card_prod,show Fintype.card F = 3 by decide,Fintype.card_coe] at p

end Adaptive
end Mettapedia.Combinatorics.WitnessRigidity
