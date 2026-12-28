import MettapediaFourColor.StraightPoleEulerDeficit
import MettapediaFourColor.StraightPoleFullCapacity

/-!
# Charge only the large vertices with overlapping neighbourhoods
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

open Port.Dual.Moment Fin.NatCast

namespace Incidence

def shared (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  if SoloAt G a then 0 else exposed G a

def toll (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ a ∈ LargeFaces G, shared G a

variable (h : StripRules R)
include geo h

theorem solo_payment (high : 9 ≤ G.degree a) (sep : SoloAt G a) :
    units G a + 36 ≤ 6 * G.degree a := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a,x),e⟩
  let n := G.degree a - 5
  have deg : G.degree a = n + 5 := (Nat.sub_add_cancel (by omega)).symm
  let z : Index n → W := petal R d
  let f (i) := G.degree (z i) = 5
  let b (i) := LastSite G (z i) (z (i+1))
  have top : 7 ≤ G.degree a := by omega
  have guard := h.site geo sep
  have bill := full_capacity f b (by omega) (strip_skip_at geo d deg guard top)
    (solo_spacing geo h d deg top sep) (direct_bound_at geo d deg guard top)
  have last : arrivals G a ≤ (Finset.univ.filter b).card := last_count geo h.toLastRules d deg top
  have rim : (Finset.univ.filter f).card = (rim_fives G a).card := by
    let c (v) : ℕ := if G.degree v = 5 then 1 else 0
    have read := sum_petals d deg geo.cyclic c
    unfold c at read
    rw [← Finset.sum_filter,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one] at read
    exact read.symm
  have := (inc_bounds (G := G) a).1
  unfold units
  omega

theorem shared_payment (high : 7 ≤ G.degree a) :
    units G a + 36 ≤ 6 * G.degree a + 6 * shared G a := by
  have old := payment geo h.toLastRules high
  have bound := excess_le (G := G) a
  unfold shared
  split
  · rename_i sep
    by_cases tall : 9 ≤ G.degree a
    · simpa using solo_payment geo h tall sep
    have small : G.degree a ≤ 8 ∧ ¬Touch G a := ⟨by omega,sep.lone geo high⟩
    rw [excess,ite_eq_left small] at old
    omega
  omega

theorem shared_twelve : 12 ≤ toll G := by
  have total := unit_demand geo h.toLastRules
  have cost := Finset.sum_le_sum (s := LargeFaces G) fun a m =>
    shared_payment geo h (a := a) (Finset.mem_filter.mp m).2
  have places : (Directions G).card = ∑ p ∈ LargeFaces G, G.degree p := by
    rw [Directions,Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ => card_neighborFinset_eq_degree G p
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
    ← Finset.mul_sum,← Finset.mul_sum,← places] at cost
  have := h.balance
  unfold toll
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
