import MettapediaFourColor.NativePuncturedConnectivity
import MettapediaFourColor.SourceConnectedFibres

/-!
# Native source interpretation supplies both connected original shores

The core preimage is connected by the proved fibre law. Its complement
is the preimage of a punctured native sphere and is connected as well.
These are actual induced source regions, independent of colouring.
-/
namespace FourColor.NativeSourceConnectedShore
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
variable {V E W : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (geometry : Geometry R)
  (G : SimpleGraph W) (original : W → V)
  (observed : G.map original = rotationPrimalGraph R)
  (onto : Function.Surjective original)
  (fibres : SourceConnectedFibres.Connected G original)

omit [Fintype V] [DecidableEq V] in
include onto fibres in
theorem core_connected (core : V) :
    (G.induce {w | original w = core}).Connected := by
  obtain ⟨v,atCore⟩ := onto core
  let : Nonempty {w | original w = core} := ⟨⟨v,atCore⟩⟩
  exact ⟨fibres core⟩

include R geometry observed onto fibres in
theorem exterior_connected (core : V) :
    (G.induce {w | original w ≠ core}).Connected := by
  apply SourceConnectedFibres.preimage_connected G original fibres onto {v | v ≠ core}
  rw [observed]
  exact NativePuncturedConnectivity.supplied R core geometry

include R geometry observed onto fibres in
theorem both (core : V) :
    (G.induce {w | original w = core}).Connected ∧
      (G.induce {w | original w ≠ core}).Connected :=
  ⟨core_connected G original onto fibres core,
    exterior_connected R geometry G original observed onto fibres core⟩

end
end FourColor.NativeSourceConnectedShore
