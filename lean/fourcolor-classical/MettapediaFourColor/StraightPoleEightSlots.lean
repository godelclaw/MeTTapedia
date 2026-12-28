import MettapediaFourColor.StraightPoleNominal

/-!
# A nonpositive large balance requires a seven or an eight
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

open Station
variable {n : ℕ} (h : Guards R) (high : 7 ≤ G.degree a) (eq : saved G a = 40)
include geo h high eq

theorem eight_slots : 8 ≤ G.degree a + largeDegree G a := by
  by_contra! less
  have seven : G.degree a = 7 := by omega
  have lone : ¬Touch G a := fun e => by have := large_iff.mpr e; omega
  have cost : (∑ _x ∈ G.neighborFinset a, 8) ≤ saved G a := by
    refine Finset.sum_le_sum fun x m => not_five_cost h ?_
    have no : G.degree x ≠ 5 := fun f => h.bad a high lone (single_seven seven lone
      ((G.mem_neighborFinset _ _).mp m) f)
    have := geo.minimum_degree x
    omega
  rw [Finset.sum_const,smul_eq_mul,card_neighborFinset_eq_degree,eq] at cost
  omega

theorem fail_alternates (low : proceeds G a ≤ 0) (d : G.Dart) (atA : d.fst = a)
    (deg : G.degree d.fst = n + 5) :
    G.degree a + largeDegree G a = 8 ∧ Alternates (n := n) (rimStations R d) := by
  subst a
  let f : Index n → Station := rimStations R d
  have u := adjusted_total f
  have w : proceeds G d.fst = payAround topSite f := by
    rw [receipt_rim geo d deg,(top_iff (geo.minimum_degree _)).mpr high]
    rfl
  have cost : ∑ i, nominal (f (i+1)) = 40 := nominal_exact geo d deg h high eq
  have units : ∑ i, weight (f (i+1)) = 10 * (G.degree d.fst + (largeDegree G d.fst : ℤ)) :=
    weights geo d deg
  rw [← w,cost,units] at u
  have min := eight_slots geo h high eq
  obtain ⟨k,s⟩ := adjusted_tight (private_flanks geo d deg h high)
    (show (∑ i, adjusted (f i) (f (i+1)) (f (i+1+1))) ≤ 0 by omega)
  change (∑ i, adjusted (f i) (f (i+1)) (f (i+1+1))) = 0 at k
  exact ⟨by omega,s⟩

end
end FourColor.Augment.Local.Straight.Surround
