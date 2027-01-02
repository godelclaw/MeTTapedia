import MettapediaFourColor.LocalPortMinorityMark

/-!
# Two measurements in each of five orientations

Rotate the two words by six positions at a time. This cycles the
diameters in order. Away from the ten measurements and the words
already excluded by multiplicity, the alternating relations have
no remaining freedom.
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Fifths
open Board

abbrev Rim := Word 10
abbrev Id := Fin 5

def seed (b : Bool) (k : Id) : Rim :=
  let v : Fin 10 → Fin 4 := if b then ![0,1,0,2,3,0,3,0,2,1] else ![0,1,0,2,3,1,0,3,0,2]
  fun j => letter (v (j - 6 * (⟨k.val, by omega⟩ : Fin 10)))

theorem full : ∀ b k, Function.Surjective (seed b k) := by decide +kernel

def samples := someAt fun k : Id => same (r := 9) (seed false k) ||| same (r := 9) (seed true k)
def rest := Board.ring 9 &&& Board.double 9 &&& Board.drop 9 samples

theorem solved : passes 9 6 rest = 0 := by decide +kernel

end Fifths

end
end FourColor.Augment.Local.Port.Dual.Minority
