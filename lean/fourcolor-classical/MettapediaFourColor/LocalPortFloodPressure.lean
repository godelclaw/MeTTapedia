import MettapediaFourColor.LocalPortFloodApproaches

/-!
# Summing the claims of pentagons on directed edges
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10


open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
variable [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) {p x y s t v w a b m : W}


def Fives (H : SimpleGraph W) [Fintype W] [H.LocallyFinite] :=
  Finset.univ.filter fun p => H.degree p = 5

def BeyondTwo (H : SimpleGraph W) [Fintype W] [H.LocallyFinite] :=
  (Fives H).filter (SmallBall H 2)

def LargeFaces (H : SimpleGraph W) [Fintype W] [H.LocallyFinite] :=
  Finset.univ.filter fun v => 7 ≤ H.degree v

omit [Finite W] in
include geo in
theorem pressure [Fintype W] (wide : Belts H) (sep : Unpaired H)
    (many : ∀ p, H.degree p = 5 → SmallBall H 2 p → ¬OneSpoke H p) :
    (Fives H).card + (BeyondTwo H).card ≤ (Directions H).card := by
  let P := Fives H
  let A := Directions H
  let hit := UsesDirection R
  have supply (p) (m : p ∈ P) :
      1 + (if SmallBall H 2 p then 1 else 0) ≤ (A.filter (hit p)).card := by
    have d := (Finset.mem_filter.mp m).2
    split
    · rename_i h
      exact two_directions geo wide h d (many p d h)
    exact seat_or_clear geo wide d (by assumption)
  have capacity (u) (m : u ∈ A) : (P.filter fun p => hit p u).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a i b j
    obtain ⟨i,l⟩ := Finset.mem_filter.mp i
    obtain ⟨j,r⟩ := Finset.mem_filter.mp j
    exact unique_approach geo wide sep (mem_directions.mp m).1
      (Finset.mem_filter.mp i).2 (Finset.mem_filter.mp j).2 l r
  have total := Finset.sum_le_sum supply
  have limit := Finset.sum_le_sum capacity
  have eq : ∑ p ∈ P, (A.filter (hit p)).card =
      ∑ u ∈ A, (P.filter fun p => hit p u).card := by
    have cnt {α : Type} (s : Finset α) (f : α → Prop) [DecidablePred f] :
        (s.filter f).card = ∑ i ∈ s, if f i then (1 : ℕ) else 0 := by
      rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    simp only [cnt]
    exact Finset.sum_comm
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,
    ← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,eq] at total
  rw [Finset.sum_const,smul_eq_mul,mul_one] at limit
  exact total.trans limit

end Flood

end
end FourColor.Augment.Local.Port.Height
