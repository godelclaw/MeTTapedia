import MettapediaFourColor.StraightPoleFitGap
import MettapediaFourColor.StraightPoleBudget

/-!
# Count what still needs an exchange after every touching rim is settled
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Port.Height.Flood

/-- Two pentagons separated by a single hexagon in the link of v. -/
def OneHex (G : SimpleGraph W) [G.LocallyFinite] (v : W) :=
  ∃ p y q, G.Adj v p ∧ G.Adj v y ∧ G.Adj v q ∧ G.Adj y p ∧ G.Adj y q ∧
    p ≠ q ∧ G.degree p = 5 ∧ G.degree y = 6 ∧ G.degree q = 5

def Unpaid (G : SimpleGraph W) [G.LocallyFinite] (v : W) :=
  8 ≤ G.degree v ∧ G.degree v ≤ 15 ∧ ¬Touch G v ∧ OneHex G v

open Classical in
def holes (G : SimpleGraph W) [Fintype W] [G.LocallyFinite] :=
  (Fives G).filter fun p => ¬Touch G p

open Classical in
def loadAt (G : SimpleGraph W) [G.LocallyFinite] (v : W) :=
  if Unpaid G v then min (capacity (G.degree v)) ((rim_fives G v).card + 6 - G.degree v)
  else 0

def remaining (G : SimpleGraph W) [Fintype W] [G.LocallyFinite] :=
  (holes G).card + ∑ v ∈ LargeFaces G, loadAt G v

theorem remaining_twelve [Fintype W]
    (euler : (Fives G).card + 6 * (LargeFaces G).card = (Directions G).card + 12)
    (bound : ∀ v, 7 ≤ G.degree v →
      (rim_fives G v).card + 6 ≤ G.degree v + loadAt G v) :
    12 ≤ remaining G := by
  classical
  have sub : Fives G ⊆ holes G ∪ (LargeFaces G).biUnion (rim_fives G) := by
    intro x m
    by_cases h : Touch G x
    · obtain ⟨v,e,a⟩ := h
      exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
        ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩,
          Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,
            (Finset.mem_filter.mp m).2⟩⟩))
    exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨m,h⟩))
  have a := (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have b := Finset.sum_le_sum (s := LargeFaces G) fun v m =>
    bound v (Finset.mem_filter.mp m).2
  have places : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,
    ← places] at b
  unfold remaining
  omega

end
end FourColor.Augment.Local.Straight.Surround
