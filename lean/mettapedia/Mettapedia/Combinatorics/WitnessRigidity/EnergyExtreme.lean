import Mettapedia.Combinatorics.WitnessRigidity.EnergySix

/-!
# The unique maximizing set and a quadratic system attaining it
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Energy

open Lift

variable {I Y : Type*} [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module F Y]
  [Fintype Y] [DecidableEq Y] {P : (I → Site) → Y}

variable {A : Finset (I → Site)} {z : Y}

theorem extreme (h : Quadratic P)
    (fiber : ∀ a, a ∈ A ↔ P a = z) (valid : ∀ a ∈ A, allowed a)
    (eq : A.card = 6^Fintype.card I) : A = thick I := by
  have g : Maximal P := by
    refine le_antisymm (ceiling h) ?_
    have b := sound_square fiber valid
    rw [eq,Nat.cast_pow,Nat.cast_ofNat,← mul_pow,pow_right_comm] at b
    exact b
  refine eq_of_subset_of_card_le ?_ (by rw [thick_card,eq])
  intro a ha
  simp only [thick,mem_filter,mem_univ,true_and]
  intro i s
  let b (j : I) := ((a j).1,(1:F))
  have p := g.horizontal h b a (fun _ => rfl)
  have f := valid b ((fiber b).mpr (p.trans ((fiber a).mp ha)))
  exact one_ne_zero (f i s)

def axes (a : I → Site) : Vec I := fun i => (a i).1 ^ 2 - 1

omit [Fintype I] [DecidableEq I] in
theorem axes_quadratic (I : Type*) : Quadratic (axes (I := I)) := by
  intro x y z
  ext i
  simp only [polar,axes,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,Prod.fst_add,Prod.fst_zero]
  ring

theorem axes_valid :
    (∀ a, a ∈ thick I ↔ axes a = 0) ∧ (∀ a ∈ thick I, allowed a) := by
  have g (a : F) : a ≠ 0 ↔ a^2 - 1 = 0 := by revert a; decide
  constructor
  · intro a
    simp only [thick,mem_filter,mem_univ,true_and,funext_iff,axes,Pi.zero_apply,g]
  intro a h i z
  exact ((mem_filter.mp h).2 i z).elim

end Energy
end Mettapedia.Combinatorics.WitnessRigidity
