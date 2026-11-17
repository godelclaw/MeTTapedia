import MettapediaFourColor.NativeSimpleCore
import MettapediaFourColor.NativeTightEarBatch

/-!
# Joint ear deletion preserves simplicity away from the retained core

The old marker has an actual retained preimage. Complete dart ancestry
therefore transports off-core simplicity through the whole batch. Tight
packing already supplies an injective core interface, so its output is
fully simple whenever the source has no off-core parallel edges.
Original-source entry and other move-preservation obligations are separate.
-/
namespace FourColor.NativeSimpleEarBatch

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeSimpleCore
open NativeThreeFringeSupply

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (selected : Finset V)
  (F : NativeEarBatch.Form R selected) (core : V) (next : F.Vertex)

theorem away (value : F.vertexMap next = core) (simple : Away R core) :
    Away F.map next := by
  apply NativeSimpleCore.transport R F.map core next F.vertexMap F.projection F.injective
    F.edge_preserved (fun d _ => F.source_preserved d)
  · intro v different same
    exact different (F.vertexInjective (same.trans value.symm))
  · exact simple

omit selected F next in
theorem tight (geometry : Geometry R)
    (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6)
    (noPair : ∀ d ∈ marked R core, R.rho (R.rho d) ∉ marked R core)
    (budget : (NativeCoreParity.oddOutside R core).card = (threes R core).card + 6)
    (noShared : ¬ NativeTightEarInterface.Shared R core)
    (simple : Away R core) (F : NativeEarBatch.Form R (threes R core)) : Simple F.map := by
  apply simple_of_core F.map (NativeTightEarBatch.marker R core F)
    (away R (threes R core) F core (NativeTightEarBatch.marker R core F)
      (NativeTightEarBatch.marker_value R core F) simple)
  exact NativeTightEarBatch.core_injective R core geometry degrees remote isolated noPair
    budget noShared F

end FourColor.NativeSimpleEarBatch
