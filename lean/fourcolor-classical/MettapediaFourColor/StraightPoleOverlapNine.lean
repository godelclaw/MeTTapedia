import MettapediaFourColor.StraightPoleTemplates
import MettapediaFourColor.StraightPoleTollMap

/-!
# A budget that omits isolated nonagons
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

/-- The earlier overlap bill, omitting every isolated vertex through degree nine. -/
def debit (G : SimpleGraph W) [G.LocallyFinite] (a : W) :=
  if G.degree a ≤ 9 ∧ ¬Touch G a then 0 else shared G a

def outstanding (G : SimpleGraph W) [G.LocallyFinite] :=
  ∑ a ∈ LargeFaces G, debit G a

omit [Fintype W] in
theorem debit_of_room (a : W) (room : (rim_fives G a).card + 7 ≤ G.degree a) :
    shared G a = 0 := by
  unfold shared exposed
  split_ifs <;> omega

theorem outstanding_zero
    (safe : ∀ a, 7 ≤ G.degree a → SoloAt G a ∨ (G.degree a ≤ 9 ∧ ¬Touch G a) ∨
      (rim_fives G a).card + 7 ≤ G.degree a) : outstanding G = 0 := by
  apply Finset.sum_eq_zero
  intro a m
  unfold debit
  split
  · rfl
  rcases safe a (Finset.mem_filter.mp m).2 with solo|small|s
  · exact ite_eq_left solo
  · contradiction
  exact debit_of_room _ s

variable {U : Type} {K : SimpleGraph U} [K.LocallyFinite] (f : K →g G)
    (inj : Function.Injective f) (deg : ∀ a, K.degree a = G.degree (f a))

include inj deg

omit [Fintype W] in
theorem debit_map (x : U) : debit K x ≤ debit G (f x) := by
  unfold debit
  split
  · exact Nat.zero_le _
  rename_i off
  have no : ¬(G.degree (f x) ≤ 9 ∧ ¬Touch G (f x)) := by
    rintro ⟨d,t⟩
    exact off ⟨(deg x).trans_le d,fun ⟨z,e,h⟩ => t ⟨_,f.map_adj e,h.trans_eq (deg z)⟩⟩
  rw [ite_eq_right no]
  exact shared_map f inj deg x

theorem outstanding_map [Fintype U] : outstanding K ≤ outstanding G := by
  classical
  have side : (LargeFaces K).image f ⊆ LargeFaces G := by
    intro x h
    obtain ⟨y,m,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp m).2.trans_eq (deg y)⟩
  unfold outstanding
  refine le_trans ?_ (Finset.sum_le_sum_of_subset side)
  rw [Finset.sum_image (fun _ _ _ _ e => inj e)]
  exact Finset.sum_le_sum fun v _ => debit_map f inj deg v

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
