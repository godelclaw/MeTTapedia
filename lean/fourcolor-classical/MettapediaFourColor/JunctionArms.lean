import MettapediaFourColor.JunctionFiveRepair

/-!
# Arbitrary-length arms retain the joint junction field

Each arm repeats a complete periodic strip, including every seam edge.
The incoming arm is read in the opposite direction; the same reversal
also acts on its ordered seven-vertex boundary. Both outgoing states come
from the single junction field.
-/
namespace FourColor.JunctionArms
open TriangularColourFlux JunctionStripPatterns JunctionFive

/-- Reading both strip coordinates backwards preserves the diagonal. -/
def oriented (r : Fin 3) (backwards : Bool) (s : State)
    (x : Fin 3) (y : Fin 7) : Colour :=
  if backwards then colour s (r-(2+x)) (6-y) else colour s (2+x) y

theorem oriented_valid : ∀ r backwards s, PeriodicTriangularStrip.Valid (oriented r backwards s) := by
  unfold PeriodicTriangularStrip.Valid
  decide +kernel

theorem recolour_injective : ∀ (c : Context) (p : Port), Function.Injective (recolour c p) := by
  decide +kernel

def pattern (c : Context) (p : Port) (s : State) (x : Fin 3) (y : Fin 7) : Colour :=
  recolour c p (oriented (sigma c) (p == 0) s x y)

theorem pattern_valid (c : Context) (p : Port) (s : State) :
    PeriodicTriangularStrip.Valid (pattern c p s) := by
  have source := oriented_valid (sigma c) (p == 0) s
  have injective := recolour_injective c p
  refine ⟨?_,?_,?_⟩
  · intro x y same
    exact source.1 x y (injective same)
  · intro x y same
    exact source.2.1 x y (injective same)
  · intro x y same
    exact source.2.2 x y (injective same)

def strip (c : Context) (p : Port) (s : State) (length : ℕ) :
    TriangularStripFlux.Colouring length 6 :=
  PeriodicTriangularStrip.colouring (pattern c p s) (pattern_valid c p s) length

theorem at_seam (c : Context) (p : Port) (s : State) (length : ℕ) (j : Fin 7) :
    (strip c p s length).value 0 j.val = expected c p s j := by
  by_cases incoming : p = 0 <;>
    simp [strip,PeriodicTriangularStrip.colouring,PeriodicTriangularStrip.value,
    PeriodicTriangularStrip.index,pattern,oriented,expected,Nat.mod_eq_of_lt j.isLt]
      <;> simp_all

def states (c : Context) (s : State) : Port → State := ![s,output c s 0,output c s 1]

theorem junction_seam (c : Context) (s : State) (admitted : phase s = portPhase c 0)
    (p : Port) (j : Fin 7) :
    colouring c s (atPort p j) = expected c p (states c s p) j := by
  have bc := boundary_contract c s admitted
  fin_cases p
  · exact required_value c s _ _ (bc.2.1 j)
  · exact required_value c s _ _ ((bc.2.2 0).2 j)
  · exact required_value c s _ _ ((bc.2.2 1).2 j)

/-- The relative phase table is the relation between the actual exterior
palettes, including the reversal of the incoming strip. -/
theorem phase_alignment : ∀ (c : Context) (p : Port) (h : Fin 3),
    (if p = 0 then sectorColour c (lowerSector p) (sigma c-h)
      else sectorColour c (upperSector p) h) =
    palette c p (permutation (portPhase c p) h) := by decide +kernel

theorem pattern_rails : ∀ (c : Context) (p : Port) (s : State),
    phase s = portPhase c p → ∀ x : Fin 3,
      pattern c p s x 0 = (sectorColour c (lowerSector p) (2+x)).castSucc ∧
      pattern c p s x 6 = (sectorColour c (upperSector p) (2+x)).castSucc := by
  decide +kernel

theorem chosen_admitted (c : Context) (s : State) (admitted : phase s = portPhase c 0) :
    ∀ p : Port, phase (states c s p) = portPhase c p := by
  intro p
  have bc := boundary_contract c s admitted
  fin_cases p
  · exact admitted
  · exact (bc.2.2 0).1
  · exact (bc.2.2 1).1

end FourColor.JunctionArms
