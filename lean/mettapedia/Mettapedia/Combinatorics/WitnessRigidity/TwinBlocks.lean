import Mettapedia.Combinatorics.WitnessRigidity.TwinSparse

/-!
# Collision directions meet every graph of a linear map
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Twin

open Lift

open Palette
variable {I Y Z : Type*} [Fintype I] [AddCommGroup Y] [Module F Y]
  [Fintype Z] [AddCommGroup Z] [Module F Z] {Q : Vec I × Vec I × Z → Y}

def Directions (Q : Vec I × Vec I × Z → Y) (x b : Vec I) : Set (Vec I × Z) :=
  {p | p.1 ≠ 0 ∧ ∃ z, Q (x,b+p.1,z+p.2) = Q (x,b-p.1,z-p.2)}

omit [Fintype I] [Fintype Z] [Module F Z] [AddCommGroup Y] [Module F Y] in
theorem reverse {x b : Vec I} {p : Vec I × Z} (v : p ∈ Directions Q x b) :
    -p ∈ Directions Q x b := by
  obtain ⟨i,z,g⟩ := v
  exact ⟨neg_ne_zero.mpr i,z,by simpa [sub_eq_add_neg] using g.symm⟩

def Blocks {X : Type*} [AddCommGroup X] [Module F X] (D : Set (X × Z)) :=
  ∀ L : X →ₗ[F] Z, ∃ d, (d,L d) ∈ D

theorem blocks (q : Quadratic Q) (s : Exact Q)
    (n : 2 * finrank F Z ≤ Fintype.card I) {x b : Vec I}
    (v : Valid x b) (small : 2 * Clash.supportSize x < Fintype.card I) : Blocks (Directions Q x b) := by
  intro L
  let e := (LinearEquiv.refl F (Vec I)).prodCongr (Energy.shear L)
  let R := Q ∘ e
  have f : Quadratic R := by
    intro a b c
    simpa only [R,polar,Function.comp_apply,map_add,map_zero] using q (e a) (e b) (e c)
  have t : Exact R := by
    intro a b
    rw [← s]
    exact ⟨fun ⟨z,h⟩ => ⟨z+L b,h⟩,fun ⟨z,h⟩ => ⟨z-L b,by change Q (a,b,z-L b+L b) = 0; rwa [sub_add_cancel]⟩⟩
  by_contra! miss
  apply n.not_gt
  apply single f t x b v _ small
  intro z a c h
  have g := move_quad f x
  have k (d : Vec I) : oddAt (move R x) (0,b,z) (0,d,0) =
      move R x (0,b+d,z) - move R x (0,b-d,z) := by simp [oddAt]
  dsimp only at h
  have i := odd_add g (0,b,z) (0,c,0) (0,a-c,0)
  rw [show (0,c,0)+(0,a-c,0) = ((0,a,0) : Vec I × Vec I × Z) by simp,k,k,k,h] at i
  have j := sub_eq_zero.mp (left_eq_add.mp i)
  by_contra l
  apply miss (a-c)
  refine ⟨sub_ne_zero.mpr l,z+L b,?_⟩
  rw [move_value,move_value,add_zero] at j
  change Q (x,b+(a-c),z+L (b+(a-c))) = Q (x,b-(a-c),z+L (b-(a-c))) at j
  rwa [map_add,map_sub L b,← add_assoc,← add_sub_assoc z] at j

end Twin
end Mettapedia.Combinatorics.WitnessRigidity
