import MettapediaFourColor.StraightPoleShiftedEnds

/-!
# The fitted wheel pays for runs of arbitrary length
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

variable (h : StripRules R)
include geo h

theorem run_payment (tall : 9 ≤ G.degree a) (safe : quietRim G a) :
    endBill G a + 36 ≤ 6 * G.degree a := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a,x),e⟩
  let n := G.degree a - 5
  have deg : G.degree a = n + 5 := (Nat.sub_add_cancel (by omega)).symm
  let z : Index n → W := petal R d
  let f (i) := G.degree (z i) = 5
  let b (i) := LastSite G (z i) (z (i+1))
  have top : 7 ≤ G.degree a := by omega
  have count : (endsAt G a).card ≤ (Finset.univ.filter (trim f)).card :=
    end_count geo h d deg top safe
  have space : ClearsFive f b := zone_spacing geo h d deg top safe
  have kept : ClearsFive (trim f) b := by
    intro i m
    obtain ⟨a,b,c,d,e,k⟩ := space i m
    exact ⟨fun v => a v.1,fun v => b v.1,fun v => c v.1,fun v => d v.1,fun v => e v.1,k⟩
  have upper := subset_bound geo h d deg tall safe.1 (trim f) (skip_trim f) (fun _ q => q.1)
  have bill := full_capacity (trim f) b (by omega) (skip_trim f) kept upper
  have last : arrivals G a ≤ (Finset.univ.filter b).card := last_count geo h.toLastRules d deg top
  have no : ¬shortPole G a := fun s => by have := s.1; omega
  rw [endBill,ite_eq_right no]
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
