import MettapediaFourColor.FanHoleFillSimple
import MettapediaFourColor.LocalPortFloodPressure

/-!
# Filling toward an already large vertex never increases their count
-/
namespace FourColor.FanHoleStar

open SimpleGraph Mettapedia.GraphTheory.FourColor
open EulerianSphere GoertzelV24FaceDualConnectedness
open Augment.Local.Port.Height.Flood

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : ℕ} [NeZero n] (R : RotationSystem V E) (d : R.D)
  (geometry : Geometry R) (arity : degree R (R.vertOf d) = n) (allowed : n = 5 ∨ n = 6)
  (boundary : Function.Injective (neighbour (n := n) R d))
  (side : Sides (rotationPrimalGraph R))

local notation "N" => neighbour (n := n) R d
local notation "F" => filled R d geometry arity allowed boundary
local notation "K" => keep (n := n) R d
local notation "J" => Identified (n := n) R d
local notation "L" => label (n := n) R d

include geometry arity allowed
include boundary

theorem degree_off_root (v : FillVertex R d) (off : v.val ≠ (N) 0) :
    degree (F) v ≤ degree R v.val := by
  rw [filled_degree]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨_,_,e⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have far : ¬ (J) (R.vertOf x) :=
    fun h => off (e.symm.trans ((label_eq_first_iff R d _).mpr h))
  simpa only [label,ite_eq_right far] using e

theorem fill_bound (high : 7 ≤ degree R ((N) 0))
    (endpoints : Function.Injective (F).endpoints)
    (v : FillVertex R d) (large : 7 ≤ (rotationPrimalGraph (F)).degree v) :
    7 ≤ degree R v.val := by
  by_cases e : v.val = (N) 0
  · rwa [e]
  rw [← SimpleSphericalBacking.degree _ endpoints] at large
  exact large.trans (degree_off_root R d geometry arity allowed boundary v e)

theorem fill_drop (endpoints : Function.Injective (F).endpoints) :
    Nat.card (rotationPrimalGraph (F)).Dart + 6 = Nat.card R.D := by
  rw [← Nat.card_congr (GoertzelV24RotationSystemPrimalGraphBacking.primalDartEquiv
    (F) endpoints), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact filled_dart_count R d geometry arity allowed boundary

end
end FourColor.FanHoleStar
