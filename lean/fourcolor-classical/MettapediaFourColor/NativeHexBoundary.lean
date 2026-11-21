import MettapediaFourColor.HexCellVariation
import MettapediaFourColor.NativeSparseSaturatedFrontier

/-!
# A source cell chain excludes the sparse saturated frontier

The reading below records a complete signed boundary identity on actual
native core darts. It permits repeated developed cells and repeated edge
labels. No source-development theorem or preservation theorem is assumed
to have been proved: supplying this reading from every recursive source
branch remains the geometric obligation.
-/
namespace FourColor.NativeHexBoundary
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V)

/-- Exact cell weights and the signed contribution of each actual core dart. -/
structure Reading where
  cells : (ℤ × ℤ) →₀ ℤ
  center : cells (0, 0) ≠ 0
  east : cells (1, 0) ≠ 0
  west : cells (-1, 0) ≠ 0
  north : cells (0, 1) ≠ 0
  south : cells (0, -1) ≠ 0
  edge : {d // d ∈ R.dartsAt core} → Fin 3 × (ℤ × ℤ)
  sign : {d // d ∈ R.dartsAt core} → ℤ
  unit : ∀ d, |sign d| ≤ 1
  identity : HexCellVariation.edges cells = ∑ d, Finsupp.single (edge d) (sign d)

theorem core_lower (reading : Reading R core) : 18 ≤ degree R core := by
  have lower := HexCellVariation.seed_boundary reading.cells reading.center reading.east
    reading.west reading.north reading.south
  have upper := HexCellVariation.boundary_le_occurrences reading.cells reading.edge
    reading.sign reading.unit reading.identity
  have actual : Fintype.card {d // d ∈ R.dartsAt core} = degree R core :=
    Fintype.card_coe _
  rw [actual] at upper
  omega

theorem not_sparse (geometry : Geometry R)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12) (reading : Reading R core) :
    ¬ NativeSparseSaturatedFrontier.Residual R core := by
  intro remaining
  obtain ⟨_, small, _, balance⟩ :=
    NativeSparseSaturatedFrontier.remaining_cases R core geometry odd remaining
  have lower := core_lower R core reading
  omega

end
end FourColor.NativeHexBoundary
