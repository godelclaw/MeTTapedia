import Mettapedia.Combinatorics.WitnessRigidity.EnergyShear
import Mettapedia.Combinatorics.WitnessRigidity.PaletteSharp

/-!
# Selecting coordinates of an affine sign restriction
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

variable {I : Type*}

theorem coordinates [Fintype I] (W : Submodule F (Vec I)) :
    ∃ k : Fin (finrank F W) → I, ∀ w : W, (∀ j, w.val (k j) = 0) → w = 0 := by
  classical
  let L : I → Dual F W := fun i => LinearMap.proj i ∘ₗ W.subtype
  have full : Submodule.span F (Set.range L) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro w hw
    have ne : w.val ≠ 0 := fun h => hw (Subtype.ext h)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact ⟨_,⟨i,rfl⟩,hi⟩
  obtain ⟨A,t,_,eq,ind⟩ := exists_linearIndependent' F L
  let b := Basis.mk ind (eq.trans full).ge
  let r := b.indexEquiv (finBasis F W).dualBasis
  refine ⟨t ∘ r.symm,fun w h => ?_⟩
  by_contra v
  obtain ⟨f,nz⟩ := Projective.exists_dual_ne_zero F v
  have mem : f ∈ Submodule.span F (Set.range (L ∘ t)) := by rw [eq,full]; trivial
  apply nz
  clear nz
  induction mem using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨i,rfl⟩ := hl
    have a := h (r i)
    simp only [Function.comp_apply,Equiv.symm_apply_apply] at a
    exact a
  | zero => rfl
  | add _ _ _ _ a b => simp [a,b]
  | smul _ _ _ a => simp [a]

def bit (x : F) : Bool := decide (x = 1)

theorem bit_eq (x y : F) (a : x ≠ 0) (b : y ≠ 0) (e : bit x = bit y) : x = y := by
  revert x y
  decide

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
