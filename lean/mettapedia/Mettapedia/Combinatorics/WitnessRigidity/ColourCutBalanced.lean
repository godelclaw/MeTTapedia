import Mettapedia.Combinatorics.WitnessRigidity.ColourCutTriangles
import Mettapedia.Combinatorics.WitnessRigidity.ColourCutSymmetry

/-!
# Reduction to one field-sensitive cut

Starting from 19 verified masks, the relabellings give exactly the
sets containing seven vertices. The seed 14960 is chosen to occur
as a prefix of the order used for the upper bound.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ColourCut.Heawood

set_option maxHeartbeats 3200000 in
theorem covered : unionBits (orbit stages) (14960 :: masks) = layer := by
  decide +kernel

theorem middle (K : Type*) [Field K] (s : V → Bool) (h : Balanced s) :
    width K s = width K (side 14960) ∨ 105 ≤ width K s := by
  obtain ⟨m, hm, eq⟩ := transfer K covered s h
  rw [eq]
  rcases List.mem_cons.mp hm with rfl | m'
  · exact .inl rfl
  · exact .inr (triangles K m m')

end Mettapedia.Combinatorics.WitnessRigidity.ColourCut.Heawood
