import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.NormNum

/-! # Every colour occurs on an odd cycle in a three-colouring

The cycle is observed through a graph homomorphism. Neither injectivity of
the observation nor any hypothesis about a recolouring history is needed.
-/

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A proper three-colouring cannot omit a colour on an odd cycle. -/
theorem Coloring.odd_cycle_colour_hit (D : G.Coloring (Fin 3)) {n : Nat}
    (large : 2 ≤ n) (odd : Odd n) (cycle : cycleGraph n →g G) (passive : Fin 3) :
    ∃ i, D (cycle i) = passive := by
  classical
  by_contra absent
  have avoid (i : Fin n) : D (cycle i) ≠ passive := fun h => absent ⟨i,h⟩
  let encode (x : Fin 3) : Bool := decide (x = if passive = 0 then 1 else 0)
  have injective : ∀ a b : Fin 3, a ≠ passive → b ≠ passive →
      encode a = encode b → a = b := by
    have finite : ∀ (p a b : Fin 3), a ≠ p → b ≠ p →
        decide (a = if p = 0 then 1 else 0) =
          decide (b = if p = 0 then 1 else 0) → a = b := by decide +kernel
    exact finite passive
  let two : (cycleGraph n).Coloring Bool := .mk (fun i => encode (D (cycle i))) (by
    intro i j adjacent same
    exact D.valid (cycle.map_adj adjacent) (injective _ _ (avoid i) (avoid j) same))
  have colourable : (cycleGraph n).Colorable 2 := by simpa using two.colorable
  have bound := colourable.chromaticNumber_le
  rw [chromaticNumber_cycleGraph_of_odd n large odd] at bound
  norm_num at bound

end SimpleGraph
