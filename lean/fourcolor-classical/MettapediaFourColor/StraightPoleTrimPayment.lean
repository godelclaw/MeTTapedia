import MettapediaFourColor.StraightPoleClearZone

/-!
# Coverage by a selected subset of direct pentagons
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

theorem zone_spacing {n : ℕ} (d : G.Dart) (num : G.degree d.fst = n + 5)
    (high : 7 ≤ G.degree d.fst) (safe : quietRim G d.fst) :
    ClearsFive (fun i : Index n => G.degree (petal R d i) = 5)
      (fun i => LastSite G (petal R d i) (petal R d (i+1))) := by
  let z : Index n → W := petal R d
  have pair (i) : Corner R d.fst (z i) (z (i+1)) := hub_corner R d geo.cyclic num i
  intro i mark
  have first := pair (i-2)
  have mid := pair (i-1)
  have last := pair (i+1)
  rw [show i-2+1 = i-1 by
    rw [show i-2 = i-1-1 by rw [sub_sub,one_add_one_eq_two],sub_add_cancel]] at first
  rw [sub_add_cancel] at mid
  rw [show i+1+1 = i+2 by abel] at last
  obtain ⟨l,u,v,w,r⟩ := clear_zone geo h high safe mark first mid (pair i) last
  exact ⟨l,u,v,w,r,last_spaced geo d num h.alone high h.shut i mark⟩


theorem trim_payment (tall : 9 ≤ G.degree a) (safe : clearRim G a) :
    units G a + 36 ≤ 6 * G.degree a := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := a)).mp (by omega)
  let d : G.Dart := ⟨(a,x),e⟩
  let n := G.degree a - 5
  have deg : G.degree a = n + 5 := (Nat.sub_add_cancel (by omega)).symm
  let z : Index n → W := petal R d
  let f (i) := G.degree (z i) = 5
  let b (i) := LastSite G (z i) (z (i+1))
  have top : 7 ≤ G.degree a := by omega
  have count : (rim_fives G a).card + (singles G a).card ≤
      2 * (Finset.univ.filter (trim f)).card := triple_count geo h d deg top safe
  have space : ClearsFive f b := zone_spacing geo h d deg top ⟨safe.1,safe.2.2⟩
  have kept : ClearsFive (trim f) b := by
    intro i m
    obtain ⟨a,b,c,d,e,k⟩ := space i m
    exact ⟨fun v => a v.1,fun v => b v.1,fun v => c v.1,fun v => d v.1,fun v => e v.1,k⟩
  have upper := subset_bound geo h d deg tall safe.1 (trim f) (skip_trim f) (fun _ q => q.1)
  have bill := full_capacity (trim f) b (by omega) (skip_trim f) kept upper
  have last : arrivals G a ≤ (Finset.univ.filter b).card := last_count geo h.toLastRules d deg top
  unfold units
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
