import Mettapedia.Combinatorics.WitnessRigidity.ProfileLiftPacked

/-!
# An example with 21 vertices and 26 edges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProfileLift
open Finset DynamicCover Profile ColourBias TreeBias BranchCount
open scoped Classical

universe u

def code21 : ℕ :=
  0x3b077604_26064d07_01000114_26064d08_3b077604_01000113_01000112_2b06a909_2c06a904_36072d03_36072d06_01000111_36073c07_36070d03_01000110_36070d02_36073c08_0100010f_36072d05_36072d02_0100010e_36073c01_36070d05_0100010d_3b077609_26064d01_0100010c_26064d00_0100010b_3b077609_36070d06_36073c00_0100010a_6b096e0c_7b09f712_6b096e0b_ab0b2c13_9b0a8d0f_61090a03_9b0a8d10_ac0b2c14_61090a02_9b0ad40a_9b0abe11_71098001_9b0abe0e_9b0ad40d_71098000_6c096e14_6b096e13_7b09f712_9b0abe11_9b0ad410_71098008_9b0ad40f_9b0abe0e_71098007_9b0a8d0d_ab0b2c0c_61090a06_ab0b2c0b_9b0a8d0a_61090a05

theorem back21 : Reversible 21 code21 := by decide +kernel

theorem valid21 : Valid back21 26 := by decide +kernel

theorem rate21 {x : ℝ} (hx : 1 ≤ x) (lt : x^42 < (3/2)^26) :
    Achievable.{u} x := valid21.rate hx lt

end Mettapedia.Combinatorics.WitnessRigidity.ProfileLift
