import MettapediaFourColor.FanHoleSite
import MettapediaFourColor.LocalPortFloodPassage
import MettapediaFourColor.NativeSimpleCore
import MettapediaFourColor.SimpleSphericalBacking

/-!
# A retained spoke cannot duplicate an edge of the fan root

The two facial triangles at the contracted edge already account
for both possible common neighbours. The operation deletes both
of these spokes from the star.
-/
namespace FourColor.FanHoleStar

open SimpleGraph Mettapedia.GraphTheory.FourColor
open EulerianSphere GoertzelV24FaceDualConnectedness
open Augment.Local.Port.Height.Flood

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

private theorem sepFive : (1 : Fin 5) ≠ -1 := by decide
private theorem sepSix : (1 : Fin 6) ≠ -1 := by decide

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

theorem distinct_boundary (simple : NativeSimpleCore.Simple R) :
    Function.Injective (N) := by
  intro i j same
  apply spoke_injective R d geometry arity allowed
  exact simple _ _ ((spoke_source R d i).trans (spoke_source R d j).symm) same

theorem rim_step (i : Fin n) : (rotationPrimalGraph R).Adj ((N) i) ((N) (i-1)) :=
  ⟨rim R d i,R.vert_rho _,back_source R d geometry arity allowed i⟩

include boundary side in
theorem no_duplicate (x : R.D) (live : (K) x) (hub : R.vertOf x = R.vertOf d) :
    ¬ (rotationPrimalGraph R).Adj ((N) 0) (R.vertOf (R.alpha x)) := by
  obtain ⟨i,rfl⟩ := hub_dart R d geometry arity allowed x hub
  have kept := (keep_chart_iff R d geometry arity allowed boundary (0,i)).mp live
  have left : (rotationPrimalGraph R).Adj ((N) 0) ((N) (-1)) := by
    simpa only [zero_sub] using rim_step R d geometry arity allowed 0
  have right : (rotationPrimalGraph R).Adj ((N) 0) ((N) 1) := by
    simpa only [sub_self] using (rim_step R d geometry arity allowed 1).symm
  have sep : (1 : Fin n) ≠ -1 := by
    rcases allowed with rfl|rfl
    · exact sepFive
    · exact sepSix
  intro e
  have eq := side (neighbour_adjacent R d (0 : Fin n)) (neighbour_adjacent R d i) e
    (neighbour_adjacent R d 1) right (neighbour_adjacent R d (-1)) left
    (fun h => kept (Finset.mem_filter.mpr ⟨Finset.mem_univ _,show 0 < (2:ℕ) by decide,
      .inr (.inl (boundary h).symm)⟩))
    (fun h => kept (Finset.mem_filter.mpr ⟨Finset.mem_univ _,show 0 < (2:ℕ) by decide,
      .inr (.inr (boundary h).symm)⟩))
  exact sep (boundary eq)

end
end FourColor.FanHoleStar
