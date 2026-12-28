import MettapediaFourColor.LocalPortTernaryRunNine
import MettapediaFourColor.StraightPoleDecagonLoad

/-!
# Paying for every length of pentagonal run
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

theorem pair_payment (tall : 9 ≤ G.degree a) (safe : quietRim G a) (free : ¬forkAt G a) :
    units G a + 36 ≤ 6 * G.degree a := by
  by_cases run : runFour G a
  swap
  · exact trim_payment geo h tall ⟨safe.1,run,safe.2⟩
  obtain ⟨n,num⟩ : ∃ n : ℕ, G.degree a = n+5 :=
    ⟨G.degree a-5, (Nat.sub_add_cancel (by omega)).symm⟩
  obtain ⟨d,rfl,beg⟩ := anchor_four geo num run
  have high : 7 ≤ G.degree d.fst := by omega
  have low (i : Index n) : G.degree (petal R d i) = 5 ∨ G.degree (petal R d i) = 6 := by
    have small : G.degree (petal R d i) ≤ 6 :=
      le_of_not_gt (fun e => safe.1 ⟨_,petal_adjacent R d _,e⟩)
    have := geo.minimum_degree (petal R d i)
    omega
  by_cases nine : n = 4
  · subst n
    exfalso
    apply h.bad d.fst high safe.1
    apply fit_rim geo runNine_order runNine_repair d num low 3
    intro i hi
    have p : 3-i ∈ ({0,1,2,3} : Finset (Index 4)) :=
      (by decide +kernel : ∀ i : Index 4, runNine.width i = 1 →
        3-i ∈ ({0,1,2,3} : Finset (Index 4))) i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,beg _ p⟩
  let f (i : Index n) := G.degree (petal R d i) = 5
  let b (i : Index n) := LastSite G (petal R d i) (petal R d (i+1))
  have clear : ClearsFive f b := zone_spacing geo h d num high safe
  have last : arrivals G d.fst ≤ (Finset.univ.filter b).card :=
    last_count geo h.toLastRules d num high
  obtain ⟨mid,w,claims,bound⟩ := rim_pairing geo h d num high safe free
  unfold units
  by_cases ten : n = 5
  · subst n
    have absent (i : Index 5) (m : ∀ j, runTen.width j = 1 → f (i-j)) : False := by
      apply h.bad d.fst high safe.1
      apply fit_rim geo runTen_order runTen_repair d num low i
      exact fun j p => Finset.mem_filter.mpr ⟨Finset.mem_univ _,m j p⟩
    have pay := decagon_load f b beg mid clear absent w bound
    omega
  have pay : 2*w + 2*(Finset.univ.filter b).card ≤ n+5 :=
    le_trans (Nat.add_le_add_right bound _) (packed_trim f b clear)
  omega

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
