import MettapediaFourColor.StraightBranchAxisSimple
import MettapediaFourColor.StraightBranchAxisPlain
import MettapediaFourColor.StraightBranchAxisOpposite
import MettapediaFourColor.StraightBranchAxisTripod
import MettapediaFourColor.StraightBranchAxisLadder
import MettapediaFourColor.StraightBranchAxisPair
import MettapediaFourColor.StraightBranchAxisLoose
import MettapediaFourColor.StraightBranchAxisSingle
import MettapediaFourColor.StraightBranchAxisTails
import MettapediaFourColor.StraightBranchAxisLong
import MettapediaFourColor.StraightBranchAxisSeparated
import MettapediaFourColor.StraightBranchAxisTwoPairs

/-!
# All degrees above six, with one geometrically located exception
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Axis
open Port.Height.Flood

variable (still : Still R) (no : ¬Supplies R)
include geo still no

theorem large7 (dh : G.degree h = 7) :
    weight G h ≤ 4 + debit G h := by
  obtain ⟨p,hp⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp (by omega)
  obtain ⟨r,row,_⟩ := RimAt.around geo dh hp
  by_cases heavy : 2 < amount (Relief.bits G r)
  · obtain ⟨j,f⟩ := turn7 _ heavy
    let s := fun i => r (i+j)
    have tip : RimAt R h s := row.add j
    simp only [layout7, Relief.bits, decide_eq_true_eq, decide_eq_false_iff_not] at f
    rcases f with
      ⟨v0, v1, v2, v3⟩ |
      ⟨v0, v1, v2, v3, v4, v5, v6⟩ |
      ⟨v0, v1, v2, v3, v4, v5, v6⟩ |
      ⟨v0, v1, v2, v3, v4, v5, v6⟩ |
      ⟨v0, v1, v2, v3, v4, v5, v6⟩ |
      ⟨v0, v1, v2, v3, v4, v5, v6⟩ |
      ⟨v0, v1, v2, v3, v4, v5, v6⟩ |
      ⟨v0, v1, v2, v3, v4, v5, v6⟩ |
      ⟨v0, v1, v2, v3, v4, v5, v6⟩ |
      ⟨v0, v1, v2, v3, v4, v5, v6⟩ |
      ⟨v0, v1, v2, v3, v4, v5, v6⟩
    · exact (Hinge.four geo dh tip still v0 v1 v2 v3).elim
    · exact twoThree7 geo still dh tip v0 v1 v2 v3 v4 v5 v6
    · exact threeOne7 geo still no dh tip v0 v1 v2 v3 v4 v5 v6
    · exact oneThree7 geo still no dh tip v0 v1 v2 v3 v4 v5 v6
    · exact twoTwo7 geo still dh tip v0 v1 v2 v3 v4 v5 v6
    · exact twoSingles7 geo still no dh tip v0 v1 v2 v3 v4 v5 v6
    · exact triple7 geo dh tip v0 v1 v2 v3 v4 v5 v6
    · exact twoOne7 geo still dh tip v0 v1 v2 v3 v4 v5 v6
    · exact apart7 geo dh tip v0 v1 v2 v3 v4 v5 v6
    · exact oneTwo7 geo still dh tip v0 v1 v2 v3 v4 v5 v6
    · exact singles7 geo still no dh tip v0 v1 v2 v3 v4 v5 v6
  rw [amount_eq row] at heavy
  have := two_each (h := h) geo (by omega)
  have := debit_pos (h := h) (G := G)
  omega

theorem large8 (dh : G.degree h = 8) :
    weight G h ≤ 8 := by
  obtain ⟨p,hp⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp (by omega)
  obtain ⟨r,row,_⟩ := RimAt.around geo dh hp
  by_cases heavy : 4 < amount (Relief.bits G r)
  · obtain ⟨j,f⟩ := turn8 _ heavy
    let s := fun i => r (i+j)
    have tip : RimAt R h s := row.add j
    simp only [layout8, Relief.bits, decide_eq_true_eq, decide_eq_false_iff_not] at f
    rcases f with
      ⟨v0, v1, v2, v3, v4⟩ |
      ⟨v0, v1, v2, v3, v4, v5, v6⟩ |
      ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ |
      ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ |
      ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ |
      ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ |
      ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ |
      ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ |
      ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩
    · exact (Wide.blockFiveRun geo dh tip (Wide.sides no).1 v0 v1 v2 v3 v4).elim
    · exact (Wide.blockTwinTriples geo dh tip (Wide.sides no).1 v0 v1 v2 v4 v5 v6).elim
    · exact fourTwo8 geo still no dh tip v0 v1 v2 v3 v4 v5 v6 v7
    · exact fourOne8 geo no dh tip v0 v1 v2 v3 v4 v5 v6 v7
    · exact oneFour8 geo no dh tip v0 v1 v2 v3 v4 v5 v6 v7
    · exact threeTwo8 geo dh tip v0 v1 v2 v3 v4 v5 v6 v7
    · exact twoThree8 geo dh tip v0 v1 v2 v3 v4 v5 v6 v7
    · exact threeSingles8 geo still no dh tip v0 v1 v2 v3 v4 v5 v6 v7
    · exact pairs8 geo still no dh tip v0 v1 v2 v3 v4 v5 v6 v7
  rw [amount_eq row] at heavy
  have := two_each (h := h) geo (by omega)
  omega

theorem large9 (dh : G.degree h = 9) :
    weight G h ≤ 12 := by
  obtain ⟨p,hp⟩ := (degree_pos_iff_exists_adj (G := G) (v := h)).mp (by omega)
  obtain ⟨r,row,_⟩ := RimAt.around geo dh hp
  by_cases heavy : 6 < amount (Relief.bits G r)
  · obtain ⟨j,f⟩ := turn9 _ heavy
    let s := fun i => r (i+j)
    have tip : RimAt R h s := row.add j
    simp only [layout9, Relief.bits, decide_eq_true_eq, decide_eq_false_iff_not] at f
    rcases f with
      ⟨v0, v1, v2, v3, v4, v5⟩ |
      ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ |
      ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8⟩
    · exact (Wide.blockSixRun geo dh tip (Wide.sides no).1 v0 v1 v2 v3 v4 v5).elim
    · exact (Wide.blockLongTriple geo dh tip (Wide.sides no).1 v0 v1 v2 v3 v5 v6 v7).elim
    · exact fiveTwo9 geo still no dh tip v0 v1 v2 v3 v4 v5 v6 v7 v8
  rw [amount_eq row] at heavy
  have := two_each (h := h) geo (by omega)
  omega

theorem high (dh : 7 ≤ G.degree h) :
    weight G h + 24 + 2 * ((G.degree h - 12 : ℕ) : ℤ) ≤
      4 * (G.degree h : ℤ) + (if h ∈ bad G then 1 else 0) := by
  by_cases f : G.degree h = 7
  · have := large7 (h := h) geo still no f
    simp only [debit, bad, Finset.mem_filter, Finset.mem_univ, f, true_and] at *
    omega
  by_cases e : G.degree h = 8
  · have := large8 (h := h) geo still no e
    split <;> omega
  by_cases k : G.degree h = 9
  · have := large9 (h := h) geo still no k
    split <;> omega
  have lower := two_each (h := h) geo (by omega)
  by_cases t : G.degree h = 10
  · have := Relief.two_missing geo no t
    split <;> omega
  by_cases u : G.degree h = 11
  · have := Relief.one_missing geo no u
    split <;> omega
  have := Relief.gaps (G := G) (h := h)
  split <;> omega

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
