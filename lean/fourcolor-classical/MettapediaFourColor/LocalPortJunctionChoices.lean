import MettapediaFourColor.LocalPortJunctionFork
import MettapediaFourColor.LocalPortJunctionArch
import MettapediaFourColor.LocalPortPlateEliminate

/-!
# Two ways for three runs to meet on a seven

For each shape, the two checks have different meanings. The first
compares the oriented requests with every actual incidence. The
second verifies that boundary exchanges reach a simultaneous filling.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

namespace Fork

def picks : List (Pick 11) :=
  [⟨5, [], [2, 6]⟩, ⟨0, [5], [9, 10]⟩, ⟨2, [0, 5], [1, 2]⟩, ⟨3, [0, 5], [6, 7]⟩,
   ⟨1, [0, 2], [0, 1, 10]⟩, ⟨4, [0, 3], [7, 8, 9]⟩, ⟨6, [5], [2, 3]⟩,
   ⟨7, [5, 6], [5, 6]⟩, ⟨8, [6, 7], [3, 4, 5]⟩]

theorem cover : frame.Covers picks := by decide +kernel

set_option maxHeartbeats 3200000 in
-- Apply the bit-parallel exchange law to all anchored eleven-site words.
theorem reach (w : Word 11) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Pick.solve picks (by decide +kernel) (Ternary.rounds 10 3) (by decide +kernel) w ok

end Fork

namespace Arch

def picks : List (Pick 11) :=
  [⟨6, [], [2, 3]⟩, ⟨3, [6], []⟩, ⟨0, [3, 6], [9, 10]⟩, ⟨8, [3, 6], [6, 7]⟩,
   ⟨2, [0, 6], [1, 2]⟩, ⟨4, [0, 3], [8, 9]⟩, ⟨5, [3, 4, 8], [7, 8]⟩,
   ⟨7, [6, 8], [3, 4]⟩, ⟨1, [0, 2], [0, 1, 10]⟩, ⟨9, [7, 8], [4, 5, 6]⟩]

theorem cover : frame.Covers picks := by decide +kernel

set_option maxHeartbeats 3200000 in
-- Apply the bit-parallel exchange law to all anchored eleven-site words.
theorem reach (w : Word 11) (ok : Proper w) : Reaches (Pick.Fills picks) w :=
  Pick.solve picks (by decide +kernel) (Ternary.rounds 10 2) (by decide +kernel) w ok

end Arch

open SimpleGraphDartRotation
variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R)

include geo

theorem Fork.repair {z : Fork.frame.Label → W} (h : Chart Fork.frame R z)
    (disk : Divides (Fork.frame.chartGraph G z) (z ∘ Fork.frame.rim))
    {q : W → Ink} (ok : Vertex.Proper (Fork.frame.chartGraph G z) q) :
    ∃ f, Vertex.Route (Fork.frame.chartGraph G z) q f ∧ Vertex.Proper G f :=
  h.route geo Fork.room disk ok (possible _ _ Fork.cover)
    (Fork.reach _ fun i => ok (h.sides geo Fork.room i))

theorem Arch.repair {z : Arch.frame.Label → W} (h : Chart Arch.frame R z)
    (disk : Divides (Arch.frame.chartGraph G z) (z ∘ Arch.frame.rim))
    {q : W → Ink} (ok : Vertex.Proper (Arch.frame.chartGraph G z) q) :
    ∃ f, Vertex.Route (Arch.frame.chartGraph G z) q f ∧ Vertex.Proper G f :=
  h.route geo Arch.room disk ok (possible _ _ Arch.cover)
    (Arch.reach _ fun i => ok (h.sides geo Arch.room i))

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
