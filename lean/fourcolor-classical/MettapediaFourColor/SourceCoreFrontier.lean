import MettapediaFourColor.SourceCoreLink
import MettapediaFourColor.NativeSimpleSaturatedFrontier

/-!
# The saturated source interface is one circuit of length eight to sixteen

The bound concerns the complete ordered original crossing interface.
Neither the contracted region nor the exterior has a size bound here.
No colouring or further reduction is inferred from the bounded length.
-/
namespace FourColor.SourceCoreFrontier
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
variable {X V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
  (remaining : NativeSimpleSaturatedFrontier.Residual R core)
  (G : SimpleGraph X) (original : X → V) (onto : Function.Surjective original)
  (observed : G.map original = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore original core)

include geometry odd remaining onto observed single in
theorem supplied : ∃ n, 8 ≤ n + 3 ∧ n + 3 ≤ 16 ∧ n + 3 = degree R core ∧
    ∃ h : cycleGraph (n + 3) →g G, Function.Injective h ∧
      ∀ v, (original v ≠ core ∧ ∃ u, original u = core ∧ G.Adj u v) ↔ ∃ i, h i = v := by
  have bounds := NativeSimpleSaturatedFrontier.remaining_cases R core geometry odd remaining
  have minimum : 3 ≤ degree R core := by omega
  obtain ⟨n,size,h,injective,interface⟩ := SourceCoreLink.at_core R geometry remaining.simple
    G original onto observed core minimum single
  exact ⟨n,by omega,by omega,size,h,injective,interface⟩

end
end FourColor.SourceCoreFrontier
