import MettapediaFourColor.StraightPoleLastFor

/-!
# Two in every three places suffice for distinct pentagons
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Fin.NatCast Port.Height.Flood

theorem mem_holes [Fintype W] : p ∈ holes G ↔ BareFive G p := by
  simp [holes,Fives,BareFive]

attribute [local instance] Classical.propDecidable

include geo in
theorem upper_incidence [Fintype W] (cov : Covered G)
    (free : NoTriangle G) (high : 7 ≤ G.degree v) :
    3 * ((holes G).filter (fun p => Via G p v)).card ≤ 2 * G.degree v := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
  let d : G.Dart := ⟨(v,x),e⟩
  let n := G.degree v - 5
  have deg : G.degree v = n + 5 := (Nat.sub_add_cancel (by omega)).symm
  let z : Index n → W := petal R d
  let f (i) := LastSite G (z i) (z (i + 1))
  let S := (holes G).filter (fun p => Via G p v)
  have pick (p) (m : p ∈ S) : ∃ i, f i ∧ G.Adj (z i) p := by
    obtain ⟨h,t⟩ := Finset.mem_filter.mp m
    exact last_for geo d deg high (mem_holes.mp h) t
  choose! slot mark touch using pick
  have small : S.card ≤ (Finset.univ.filter f).card := by
    apply Finset.card_le_card_of_injOn slot
    · exact fun p m => Finset.mem_filter.mpr ⟨Finset.mem_univ _,mark p m⟩
    intro p m q k eq
    exact one_bare geo cov free (mem_holes.mp (Finset.mem_filter.mp m).1)
      (mem_holes.mp (Finset.mem_filter.mp k).1) (touch p m) (by rw [eq]; exact touch q k)
  have b := thirds f (no_three_last geo d deg cov free high)
  change 3 * S.card ≤ _
  omega

end
end FourColor.Augment.Local.Straight.Surround
