import Mettapedia.GraphTheory.FourColor.ZigzagTubePhaseReduction
import Mettapedia.GraphTheory.FourColor.ZigzagTubeBoundaryGSLT

/-!
# Phase-aware corridor reconstruction in compositional routes

Each cell maps an actual colouring witness at one fixed joint boundary
word to a colouring of the longer literal tube. Two cells compose through
the same intermediate colouring. Arbitrary surrounding routes and joint
boundary predicates are retained. No equality of counts is asserted.
-/

namespace Mettapedia.GraphTheory.FourColor.ZigzagTubePhaseGSLT

open Mettapedia.GSLT.Ultrainfinite Mettapedia.GSLT.LooseRelationEquipment
open Mettapedia.GSLT.RelationalRouteSemantics
open ZigzagRing OpenTangleWitnessComposition ZigzagTubeBoundaryGSLT
open Fin.NatCast

noncomputable section
variable (k : ℕ) [NeZero k]

def reconstruction (phase : Fin k) (n : ℕ) :
    Cell id id (colourRelation (phasedTube k (phase + 1) n))
      (colourRelation (phasedTube k phase (n + 2))) where
  map := fun {x y} witness => Classical.choice <|
    (nonempty_colourRelation_iff _ x y).mpr <|
      phasedTube_reconstruct k phase n x y ⟨witness.val, witness.property⟩

def reconstructionTwice (phase : Fin k) (n : ℕ) :
    Cell id id (colourRelation (phasedTube k ((phase + 1) + 1) n))
      (colourRelation (phasedTube k phase ((n + 2) + 2))) :=
  Cell.vcomp (reconstruction k (phase + 1) n) (reconstruction k phase (n + 2))

/-- The second cell consumes the exact witness produced by the first cell. -/
theorem reconstructionTwice_map (phase : Fin k) (n : ℕ)
    {x y : Fin k → Color}
    (w : colourRelation (phasedTube k ((phase + 1) + 1) n) x y) :
    (reconstructionTwice k phase n).map w =
      (reconstruction k phase (n + 2)).map ((reconstruction k (phase + 1) n).map w) := rfl

def reconstructionMany (phase : Fin k) (n r : ℕ) :
    Cell id id (colourRelation (phasedTube k (phase + (r : Fin k)) n))
      (colourRelation (phasedTube k phase (n + 2 * r))) where
  map := fun {x y} witness => Classical.choice <|
    (nonempty_colourRelation_iff _ x y).mpr <|
      phasedTube_reconstruct_many k phase n r x y ⟨witness.val, witness.property⟩

def event (phase : Fin k) (n : ℕ) : Event ⟨k⟩ ⟨k⟩ :=
  .piece ⟨(tube k n).V, (tube k n).I, phasedTube k phase n⟩

def route (phase : Fin k) (n : ℕ) : Route Event ⟨k⟩ ⟨k⟩ :=
  .cons (event k phase n) (.refl _)

def replacementTwice (phase : Fin k) (n : ℕ) :
    colouring.Replacement (route k ((phase + 1) + 1) n)
      (route k phase ((n + 2) + 2)) :=
  Cell.hcomp (reconstructionTwice k phase n) (Cell.id _)

def inContextTwice {a b : Interface} (initial : Route Event a ⟨k⟩)
    (phase : Fin k) (n : ℕ) (final : Route Event ⟨k⟩ b) :
    colouring.Replacement ((initial.append (route k ((phase + 1) + 1) n)).append final)
      ((initial.append (route k phase ((n + 2) + 2))).append final) :=
  colouring.replaceInContext initial (replacementTwice k phase n) final

/-- Any joint exterior requirement survives both reconstructions. -/
theorem boundary_predicate_twice {a b : Interface} (initial : Route Event a ⟨k⟩)
    (phase : Fin k) (n : ℕ) (final : Route Event ⟨k⟩ b)
    (outside : colouring.State a → colouring.State b → Prop) :
    (∃ x y, colouring.Supports
      ((initial.append (route k ((phase + 1) + 1) n)).append final) x y ∧ outside x y) →
    ∃ x y, colouring.Supports
      ((initial.append (route k phase ((n + 2) + 2))).append final) x y ∧ outside x y := by
  rintro ⟨x, y, h, hx⟩
  exact ⟨x, y, colouring.supports_of_replacement
    (inContextTwice k initial phase n final) h, hx⟩

end
end Mettapedia.GraphTheory.FourColor.ZigzagTubePhaseGSLT
