import MettapediaFourColor.StraightPoleEndHigh

/-!
# Necessary separated clusters with no bound on the number of large faces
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
def Scattered (G : SimpleGraph W) [G.LocallyFinite] (I : Finset W) :=
  ∀ s : Finset W, (G.induce (s : Set W)).Preconnected → (∀ p ∈ s, G.degree p = 5) →
    (∀ p ∈ s, ¬ SeesEight G p) → (s ∩ I).card ≤ 1

structure Required (G : SimpleGraph W) [G.LocallyFinite] : Prop where
  high : 60 + tollTotal G + 2 * isolated G ≤
    3 * (LargeFaces G).card + 2 * (sixTotal G + hotLoss G)
  groups : ∃ I ⊆ low G, Separate G I ∧ Scattered G I ∧
    48 + surplus G + isolated G ≤ sixTotal G + hotLoss G + 6 * I.card

include geo in
theorem necessary (h : Guards R) (blocked : ¬SmallMove geo)
    (double : ¬DoubleMove geo) : Required G := by
  obtain ⟨I,sub,sep,eq⟩ := packing geo h blocked double
  have rule := close_or_move geo h (branch_leaf geo h blocked) double
  exact ⟨high_budget geo h blocked double, I, sub, sep,
    fun _ => one_per_cluster rule sub sep, eq⟩

/-- Only neighbours of pentagons are restricted. -/
def LowContact (G : SimpleGraph W) [G.LocallyFinite] : Prop :=
  ∀ p x, G.degree p = 5 → G.Adj p x → G.degree x = 5 ∨ G.degree x = 7

def Divided (G : SimpleGraph W) [G.LocallyFinite] (I : Finset W) :=
  ∀ s : Finset W, (G.induce (s : Set W)).Preconnected → (∀ p ∈ s, G.degree p = 5) →
    (s ∩ I).card ≤ 1

omit [Fintype W] in
theorem quiet (contact : LowContact G) (five : G.degree p = 5) : ¬SeesEight G p := by
  rintro ⟨x,e,high⟩
  have := contact _ _ five e
  omega

theorem no_extra (contact : LowContact G) : sixTotal G = 0 ∧ hotLoss G = 0 := by
  constructor
  · apply Finset.sum_eq_zero
    intro x _
    unfold sixAt
    split
    next six =>
      apply Finset.sum_eq_zero
      intro p m
      unfold vote
      split
      next t =>
        have := contact p x t.1 (show G.Adj x p by simpa using m).symm
        omega
      rfl
    rfl
  apply Finset.sum_eq_zero
  intro p m
  obtain ⟨a,seen⟩ := Finset.mem_filter.mp m
  exact False.elim (quiet contact (mem_active.mp a).1 seen)

theorem isolated_groups (req : Required G) (contact : LowContact G) :
    20 ≤ (LargeFaces G).card ∧
    ∃ I ⊆ active G, Separate G I ∧ Divided G I ∧ 8 ≤ I.card := by
  obtain ⟨high,I,sub,sep,spaced,bill⟩ := req
  obtain ⟨a,b⟩ := no_extra contact
  refine ⟨by omega,I,sub.trans (Finset.filter_subset _ _),sep,?_,by omega⟩
  exact fun s conn five => spaced s conn five fun _ x => quiet contact (five _ x)


end EndCount

end
end FourColor.Augment.Local.Straight.Surround
