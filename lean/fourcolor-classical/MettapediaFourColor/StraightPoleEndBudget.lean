import MettapediaFourColor.StraightPoleEndPack

/-!
# The shortage imposed by Euler's identity
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

namespace EndCount
open scoped Classical
/-- Unused capacity at a vertex of degree at least seven. -/
def spare (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  4 * (G.degree a - 6) - received G a

def surplus (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ a ∈ LargeFaces G, spare G a

include geo in
theorem capacity (large : 7 ≤ G.degree a) :
    received G a + spare G a + 24 = 4 * G.degree a ∧
    4 * (G.degree a - 6) - 2 * G.degree a / 3 ≤ spare G a := by
  have := receive_bound geo a
  unfold spare
  omega

include geo in
theorem budget (h : Guards R) :
    48 + surplus G + isolated G ≤ sixTotal G + hotLoss G + ∑ p ∈ low G, loss G p := by
  have exact_sum := Finset.sum_congr (s₁ := LargeFaces G) rfl
    (fun a m => (capacity geo (a := a) (Finset.mem_filter.mp m).2).1)
  have places : (Directions G).card = ∑ a ∈ LargeFaces G, G.degree a := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    smul_eq_mul,← Finset.mul_sum,← places] at exact_sum
  have source := sent geo
  rw [split_total geo] at source
  have := h.balance
  unfold surplus
  omega

/-- A necessary packing in the absence of an improvement. -/
def Packed (G : SimpleGraph W) [G.LocallyFinite] : Prop :=
  ∃ I ⊆ low G, Separate G I ∧
    48 + surplus G + isolated G ≤ sixTotal G + hotLoss G + 6 * I.card

include geo in
theorem packing (h : Guards R) (blocked : ¬SmallMove geo)
    (double : ¬DoubleMove geo) : Packed G := by
  obtain ⟨I,opt⟩ := Selection.select G (low G) (fun _ => 0)
  have rule := close_or_move geo h (branch_leaf geo h blocked) double
  exact ⟨I,opt.subset,opt.free,(budget geo h).trans (Nat.add_le_add_left
    (pack geo h blocked rule opt) _)⟩


end EndCount

end
end FourColor.Augment.Local.Straight.Surround
