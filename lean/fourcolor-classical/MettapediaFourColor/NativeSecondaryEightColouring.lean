import MettapediaFourColor.NativeSecondaryCoreFold
import MettapediaFourColor.NativeEightOddColouring

/-!
# Absorbing a secondary core closes a nine-odd four-star

The unmerged exceptional neighbour loses two incidences. The odd opposite
neighbour is merged into the marked vertex, leaving at most eight odd
vertices outside it. The closed eight-odd theorem colours the actual
smaller sphere and the four-fold reconstructs a complete input colouring.
No smaller-colouring hypothesis is assumed.
-/
namespace FourColor.NativeSecondaryEightColouring

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianFourStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4) (minimum : ∀ v, 3 ≤ degree R v)
  (legal : LegalPair R d) (side : Fin 4) (unmerged : side = 1 ∨ side = 3)

include geometry four minimum legal unmerged

theorem colourable
    (old : ∀ v, v ≠ neighbour R d 0 → v ≠ neighbour R d side → degree R v ≤ 6)
    (secondary : degree R (neighbour R d side) ≤ 8)
    (remote : ∀ v, v ≠ neighbour R d 0 →
      ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (neighbour R d 0)).card ≤ 9)
    (opposite : Odd (degree R (neighbour R d 2))) :
    (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨sphere, _, higher, lower, account, reconstruct⟩ :=
    NativeSecondaryCoreFold.strict_operation R d geometry four minimum legal side unmerged
      old secondary remote
  have paid : (NativeCoreParity.oddOutside
      (reduced R d geometry four minimum legal) (vertexLabel R d legal (neighbour R d 0))).card
      ≤ 8 := by
    rw [ite_eq_left opposite] at account
    omega
  have complete := NativeEightOdd.colourable _ _ sphere higher lower paid
  obtain ⟨full, _⟩ := reconstruct complete.some
  exact ⟨full⟩

end
end FourColor.NativeSecondaryEightColouring
