import MettapediaFourColor.StripNeighbourRepair
import MettapediaFourColor.StripFoldAmbient

/-!
# A proper repair state can leave the path-fold input class

The intermediate boundary of the neighbour-release branch cannot extend
to the auxiliary quotient. Four actual vertex constraints force a palette
collision. The obstruction concerns compatibility with the quotient, not
properness of the exterior or feasibility of the five-vertex preparation.
-/

namespace FourColor.StripFoldRepairInvariant

open SimpleGraph Color TriangleStripAnchors StripResponseSummary

def middle : Boundary := ![c1,c0,c3,c0,c3,c2,c0,c2,c1,c0,c3]

theorem forced_one : ∀ x : Color, x ≠ c0 → x ≠ c2 → x ≠ c3 → x = c1 := by
  decide +kernel
theorem forced_two : ∀ x : Color, x ≠ c0 → x ≠ c1 → x ≠ c3 → x = c2 := by
  decide +kernel

/-- The failure is derived from neighbouring palettes, without enumerating
quotient colourings or repair strategies. -/
theorem no_middle_quotient {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (read : input0099.graph →g G) (injective : Function.Injective read)
    (covers : ∀ i ∈ StripSpinePreparation.core, ∀ v, G.Adj (read i) v →
      ∃ j, input0099.graph.Adj i j ∧ read j = v)
    (C : (StripFoldAmbient.reduced G read injective).Coloring Color)
    (boundary : ∀ i, C (StripFoldAmbient.fold G read injective (read (port i))) = middle i) :
    False := by
  let value (i : Fin 19) := C (StripFoldAmbient.fold G read injective (read i))
  have edge (u v : Fin 19) (um : u ≠ 12) (vm : v ≠ 12)
      (adj : input0099.graph.Adj u v) : value u ≠ value v :=
    C.valid (SimpleGraph.map_adj_apply' (read.map_adj adj)
      (StripFoldAmbient.uncollapsed G read injective covers
        (StripFoldAmbient.endpoint_live G read injective u um)
        (StripFoldAmbient.endpoint_live G read injective v vm) (read.map_adj adj)))
  have outside (u : Fin 19) (i : Fin 11) (um : u ≠ 12)
      (adj : input0099.graph.Adj u (port i)) : value u ≠ middle i := by
    rw [← boundary i]
    exact edge u (port i) um
      ((by decide +kernel : ∀ i : Fin 11, port i ≠ 12) i) adj
  have three : value 14 = c1 := forced_one _
    (outside 14 6 (by decide) (by decide +kernel))
    (outside 14 5 (by decide) (by decide +kernel))
    (outside 14 4 (by decide) (by decide +kernel))
  have two : value 13 = c2 := forced_two _
    (outside 13 3 (by decide) (by decide +kernel))
    (by rw [← three]; exact edge 13 14 (by decide) (by decide) (by decide +kernel))
    (outside 13 4 (by decide) (by decide +kernel))
  have six : value 17 = c1 := forced_one _
    (outside 17 9 (by decide) (by decide +kernel))
    (by rw [← two]; exact edge 17 13 (by decide) (by decide) (by decide +kernel))
    (outside 17 10 (by decide) (by decide +kernel))
  have five : value 16 = c2 := forced_two _
    (outside 16 1 (by decide) (by decide +kernel))
    (by rw [← six]; exact edge 16 17 (by decide) (by decide) (by decide +kernel))
    (outside 16 2 (by decide) (by decide +kernel))
  exact edge 16 13 (by decide) (by decide) (by decide +kernel) (five.trans two.symm)

end FourColor.StripFoldRepairInvariant
