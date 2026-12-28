import MettapediaFourColor.LocalPortTernaryOpenRow
import MettapediaFourColor.LocalPortTernaryTransfer
import MettapediaFourColor.LocalPortArcMove

/-!
# Two choices at a seven with its other large neighbour exposed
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


theorem arc_via {s : ℕ} (O : Layout n (s+2)) (j : ℕ) (inside outside : List ℕ)
    (lo : Arc.atSlot (s := s) j ≠ 0) (hi : Arc.atSlot j ≠ Fin.last (s+1))
    (test : check (s+1) (sweep (s+1)
      (moved (Arc.atSlot (s := s) j) (sweep (s+1) (exposed O) inside)) outside) = 0) :
    Arc.Via O j :=
  route (sweep_sound outside (moved_sound lo hi (sweep_sound inside (exposed_sound O)))) test

def gapLeft : Layout 2 10 := arcLayout 8 ![1,1,3,1,1,1,0]
def gapRight : Layout 2 10 := arcLayout 8 ![1,1,1,3,1,1,0]

theorem gapLeft_span : Arc.Span gapLeft := by
  refine ⟨?_,by decide +kernel,fun _ => rfl⟩
  intro i
  fin_cases i <;> decide +kernel

theorem gapRight_span : Arc.Span gapRight := by
  refine ⟨?_,by decide +kernel,fun _ => rfl⟩
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 32768
set_option Elab.async false

theorem gapLeft_short : Arc.Via gapLeft 2 :=
  arc_via gapLeft 2 [] (rounds 9 3) (by decide) (by decide) (by decide +kernel)

theorem gapLeft_long : Arc.Via gapLeft 5 :=
  arc_via gapLeft 5 [] (rounds 9 3) (by decide) (by decide) (by decide +kernel)

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
