import MettapediaFourColor.ParallelNoFourCurvature
import MettapediaFourColor.FiniteBipyramid

/-!
# Degree-four fringe prevents the two-odd interior lower bound

The triangular bipyramid is a literal spherical cap with a three-valent
tip adjacent to a four-valent marked core. Only its opposite pole is odd
off that seam. Thus the two-interior-odd bound requires its stated
three/five/six degree condition. This is a geometric control, with no
colouring data.
-/
namespace FourColor.ThreeTipFourFringeObstruction

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

abbrev V := BipyramidDarts.Vertex (Fin 3)
def map := FiniteBipyramid.system 0
def core : V := .inl 0
def tip : V := .inr false

theorem geometry : Geometry map :=
  BipyramidDarts.geometry (FiniteBipyramid.cycle 0) 0 (FiniteBipyramid.no_fixed 0)
    (FiniteBipyramid.cyclic 0)

theorem edge : (rotationPrimalGraph map).Adj core tip :=
  (BipyramidDarts.pole_adj (FiniteBipyramid.cycle 0) 0
    (FiniteBipyramid.no_fixed 0) false 0).symm

theorem tip_three : degree map tip = 3 :=
  BipyramidDarts.degree_north (FiniteBipyramid.cycle 0) 0 (FiniteBipyramid.no_fixed 0)

theorem other_four : ∃ v, v ≠ core ∧ v ≠ tip ∧ degree map v = 4 := by
  refine ⟨.inl 1,by decide,by decide,?_⟩
  exact BipyramidDarts.degree_rim (FiniteBipyramid.cycle 0) 0 (FiniteBipyramid.no_fixed 0) 1

theorem interior_single : ParallelCapOddBudget.interior map core tip = {.inr true} := by
  ext v
  simp only [ParallelCapOddBudget.interior,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_singleton]
  rcases v with i | pole
  · have four : degree map (.inl i) = 4 :=
      BipyramidDarts.degree_rim (FiniteBipyramid.cycle 0) 0 (FiniteBipyramid.no_fixed 0) i
    rw [four]
    norm_num [core,tip,Nat.odd_iff]
    simp
  · cases pole
    · have three : degree map (.inr false) = 3 := tip_three
      rw [three]
      norm_num [core,tip,Nat.odd_iff]
    · have three : degree map (.inr true) = 3 :=
        BipyramidDarts.degree_south (FiniteBipyramid.cycle 0) 0 (FiniteBipyramid.no_fixed 0)
      rw [three]
      norm_num [core,tip,Nat.odd_iff]
      simp

theorem fails_two_interior : ¬ 2 ≤ (ParallelCapOddBudget.interior map core tip).card := by
  rw [interior_single,Finset.card_singleton]
  decide

end
end FourColor.ThreeTipFourFringeObstruction
