import MettapediaFourColor.StraightPoleCrowded

/-!
# Two crowded heptagons cannot touch in an obstruction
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

open GeometricWheelIndependentHats (seam)
open Fin.NatCast

open Port.Dual

variable (h : Guards R)

include geo h in
theorem crowded_sides (crowd : Crowded G a) (ab : G.Adj a b) (db : G.degree b ≠ 5)
    (ax : G.Adj a x) (bx : G.Adj b x) :
    G.degree x = 5 ∧ ∃ t, G.Adj a t ∧ G.Adj x t ∧ G.degree t = 5 := by
  obtain ⟨d,rfl,rfl⟩ := present_end geo ab crowd.1
  have hub : G.degree d.fst = 2 + 5 := crowd.1
  have near := crowded_flanks geo d hub h crowd db
  let P := fun i : Index 2 => places R d i
  have inn (i : Index 2) : G.Adj d.fst (P i) := petal_adjacent R d _
  have con (i : Index 2) : G.Adj (P i) (P (i+1)) := places_adj geo d hub i
  by_cases zero : x = P 0
  · subst x
    exact ⟨near 0 (.inl rfl),P 6,inn 6,(con 6).symm,near 6 (by simp)⟩
  have lr : x = P 2 := ((two_corners geo d hub ax bx (inn 0) (con 0).symm zero).resolve_left
    (fun p => zero p.1)).1
  subst x
  exact ⟨near 2 (by simp),P 3,inn 3,con 2,near 3 (by simp)⟩

include geo h in
theorem crowded_supply (left : Crowded G a) (right : Crowded G b) (ab : G.Adj a b) :
    OppositeWings G := by
  obtain ⟨d,rfl,rfl⟩ := present_end geo ab left.1
  have hub : G.degree d.fst = 2 + 5 := left.1
  let P := fun i : Index 2 => places R d i
  have inn (i : Index 2) : G.Adj d.fst (P i) := petal_adjacent R d _
  have con (i : Index 2) : G.Adj (P i) (P (i+1)) := places_adj geo d hub i
  obtain ⟨dx,t,at',xt,dt⟩ := crowded_sides geo h left ab
    (by rw [right.1]; decide) (inn 0) (con 0).symm
  obtain ⟨dy,u,bu,yu,du⟩ := crowded_sides geo h right ab.symm
    (by rw [left.1]; decide) (con 1) (inn 2)
  have diff : P 0 ≠ P 2 := fun e => (show (0 : Index 2) ≠ 2 by decide)
    (neg_injective (petal_injective R d geo.cyclic hub e))
  exact ⟨_,_,P 0,P 2,t,u,ab,inn 0,(con 0).symm,inn 2,con 1,diff,
    at',xt,bu,yu,left.1,right.1,dx,dy,dt,du⟩

def CrowdedApart (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ ⦃a b⦄, Crowded G a → Crowded G b → ¬G.Adj a b

include geo h in
theorem crowded_apart (none : ¬OppositeWings G) : CrowdedApart G :=
  fun _ _ l r e => none (crowded_supply geo h l r e)

end
end FourColor.Augment.Local.Straight.Surround
