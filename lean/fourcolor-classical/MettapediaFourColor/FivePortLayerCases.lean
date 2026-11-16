import MettapediaFourColor.FivePortLayerRegistration

/-!
# The sixteen geometric role cases of one joint layer law

These are small checks of a common generated relation, not independent
colouring certificates for graphs. All supported fields are reconstructed
by the shared witness theorem. Geometric registration reduces arbitrary
port placements to these cases; native supply is a separate consumer.
-/
namespace FourColor.FivePortLayerCases

open FivePortLayerCode

set_option maxRecDepth 65536
set_option maxHeartbeats 0
-- Each declaration checks the generated relation against its 211 minimal supports.

theorem checked31 : check 31 = true := by decide +kernel

theorem checked47 : check 47 = true := by decide +kernel

theorem checked55 : check 55 = true := by decide +kernel

theorem checked79 : check 79 = true := by decide +kernel

theorem checked87 : check 87 = true := by decide +kernel

theorem checked91 : check 91 = true := by decide +kernel

theorem checked93 : check 93 = true := by decide +kernel

theorem checked103 : check 103 = true := by decide +kernel

theorem checked107 : check 107 = true := by decide +kernel

theorem checked151 : check 151 = true := by decide +kernel

theorem checked155 : check 155 = true := by decide +kernel

theorem checked167 : check 167 = true := by decide +kernel

theorem checked171 : check 171 = true := by decide +kernel

theorem checked173 : check 173 = true := by decide +kernel

theorem checked179 : check 179 = true := by decide +kernel

theorem checked341 : check 341 = true := by decide +kernel

theorem checked_of_form (mask : Nat) (member : mask ∈ FivePortLayerRegistration.forms) :
    check mask = true := by
  simp only [FivePortLayerRegistration.forms,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked31
  · exact checked47
  · exact checked55
  · exact checked79
  · exact checked87
  · exact checked91
  · exact checked93
  · exact checked103
  · exact checked107
  · exact checked151
  · exact checked155
  · exact checked167
  · exact checked171
  · exact checked173
  · exact checked179
  · exact checked341

end FourColor.FivePortLayerCases
