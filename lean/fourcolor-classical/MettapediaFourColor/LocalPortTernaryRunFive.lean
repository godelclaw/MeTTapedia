import MettapediaFourColor.LocalPortTernaryOpenRow
import MettapediaFourColor.LocalPortTernaryTransfer
import MettapediaFourColor.LocalPortArcDouble

/-!
# Two ends of a path on five pentagons
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Ternary

open EvenWheelBoundaryReading
variable {n : ℕ}


theorem double_via {s : ℕ} (O : Layout n (s+2)) (j m : ℕ) (outside : List ℕ)
    (lo : Arc.atSlot (s := s) j ≠ 0) (hi : Arc.atSlot j ≠ Fin.last (s+1))
    (lo' : Arc.atSlot (s := s) m ≠ 0) (hi' : Arc.atSlot m ≠ Fin.last (s+1))
    (test : check (s+1) (sweep (s+1)
      (moved (Arc.atSlot (s := s) m) (moved (Arc.atSlot (s := s) j) (exposed O))) outside) = 0) :
    Arc.DoubleVia O j m :=
  route (sweep_sound outside (moved_sound lo' hi' (moved_sound lo hi (exposed_sound O)))) test

def runFive : Layout 0 10 := arcLayout 8 ![1,3,3,1,0]

theorem runFive_span : Arc.Span runFive := by
  refine ⟨?_,by decide +kernel,fun _ => rfl⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

theorem runFive_exchange : Arc.DoubleVia runFive 1 7 :=
  double_via runFive 1 7 (rounds 9 3) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
