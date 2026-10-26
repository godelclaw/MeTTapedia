import MettapediaFourColor.OctahedralJunctionMesh
import Mathlib.Data.List.FinRange

/-! # Exact coordinate interpretation of the mesh input -/

namespace FourColor.OctahedralJunctionMesh

set_option maxRecDepth 65536

def latticePoints : List (Fin 3 → ℤ) :=
  (List.range 11).flatMap fun x => (List.range 11).flatMap fun y =>
    ((List.range 11).filter fun z => decide
      (|(x : ℤ)-5|+|(y : ℤ)-5|+|(z : ℤ)-5| = 9)).map fun z =>
        ![(x : ℤ)-5,(y : ℤ)-5,(z : ℤ)-5]

theorem coordinate_enumeration : List.ofFn coordinate = latticePoints := by decide +kernel

theorem coordinates_injective : Function.Injective coordinate := by
  apply List.nodup_ofFn.mp
  decide +kernel

theorem interior_incidence_exact : ∀ u v : V, v ∈ inner u ↔ latticeEdge u v := by
  decide +kernel

end FourColor.OctahedralJunctionMesh
