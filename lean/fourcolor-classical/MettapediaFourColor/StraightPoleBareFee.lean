import MettapediaFourColor.StraightPoleLowFee

/-!
# Localizing the exceptional fee at a bare pentagon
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

namespace Balance
open Station
open scoped Classical
variable {n : ℕ}

variable (h : Guards R) (d : G.Dart)
include geo h

theorem no_bare_at_low (l : G.degree d.fst ≠ 6) (i : Index n) :
    bare G (places R d i) = 0 := by
  have adj : G.Adj (places R d i) d.fst := (petal_adjacent R d _).symm
  unfold bare
  split
  next b => exact (l (bare_hex geo h.cov b.1 b.2 adj)).elim
  rfl

theorem bare_place (num : G.degree d.fst = 6) (i : Index 1) :
    bare G (places R d (i+1)) ≤ possibleBare (rowTier R d) i := by
  let z : Index 1 → W := places R d
  have rim (j) : G.Adj (z j) (z (j+1)) := places_adj geo d (n := 1) num _
  have star (j) : G.Adj d.fst (z j) := petal_adjacent R d _
  have test (j) := tier_of (geo.minimum_degree (z j))
  unfold bare
  split
  next b =>
    have outer (k m : Index 1) (e : G.Adj (z (i+1)) (z m)) (g : G.Adj (z m) (z k))
        (ne : z (i+1) ≠ z k) : rowTier R d k ≠ 5 := by
      intro t
      exact h.stop b ((test k).1.mp t) ne (star _).symm e (star _) (star _) g
    have ne := places_ne geo d (n := 1) num (i-1)
    rw [sub_add_cancel] at ne
    have l := outer (i-1) i (rim i).symm (by simpa using (rim (i-1)).symm) ne.symm
    have r := outer _ _ (rim (i+1)) (rim (i+1+1)) (places_ne geo d (n := 1) num (i+1))
    have four : rowTier R d (i+1) = 5 := (test _).1.mpr b.1
    have left : rowTier R d i = 6 :=
      (test _).2.1.mpr (bare_hex geo h.cov b.1 b.2 (rim i).symm)
    have right : rowTier R d (i+1+1) = 6 :=
      (test _).2.1.mpr (bare_hex geo h.cov b.1 b.2 (rim _))
    exact le_of_eq (ite_eq_left ⟨four,left,right,l,r⟩).symm
  unfold possibleBare
  split <;> decide

end Balance

end
end FourColor.Augment.Local.Straight.Surround
