import MettapediaFourColor.ChargeBound
import FourColor.Unavoidability

/-! # The universal transfer cap as a semantic charge certificate

Gonthier and Werner's discharging argument, as ported by Chris Emery,
already bounds the outgoing transfer at every dart by five. The same
bound controls the net incoming transfer, independently of the part
fitted at the receiving hub. Its catalogue soundness premise is retained.
-/

namespace FourColor.ChargeBound

/-- Every part inherits the existing five-unit transfer cap. No local
refinement check or additional configuration certificate is required. -/
theorem five (sound : RedpartSound theRedpart) (p : Part) : ChargeBound p 5 := by
  intro D _ G x hx _
  have cap := Hypermap.dscore1_le_five sound hx.mce (G.edge (G.face (G.face x)))
  unfold Hypermap.dscore2
  omega

end FourColor.ChargeBound
