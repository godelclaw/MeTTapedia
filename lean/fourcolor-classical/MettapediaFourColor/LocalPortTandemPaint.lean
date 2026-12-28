import MettapediaFourColor.LocalPortTandemFrame

/-!
# Realising the two wings on one chart
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Tandem
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
open Ternary Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open Plate
set_option maxHeartbeats 1400000

theorem paint (w : Word 10) (ok : Fill w) : frame.Possible w := by
  obtain ⟨p,a,b,t,d,c,r,p0,bc,
    ⟨a0,a1,a2,b4,b5,t2,t3,t4,ab,ta,tb⟩,
    ⟨d0,d9,d8,c6,c5,r8,r7,r6,dc,rd,rc⟩,pa,pb,pd,pc⟩ := ok
  let m : Fin 17 → Ink := ![p,a,b,t,d,c,r,w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 9]
  refine ⟨m,?_,?_⟩
  · intro j
    change Fin 10 at j
    fin_cases j <;> rfl
  intro j
  change Fin 7 at j
  fin_cases j
  · intro i
    change Fin 5 at i
    fin_cases i <;> assumption
  · intro i
    change Fin 6 at i
    fin_cases i <;> first | assumption | apply Ne.symm; assumption
  · intro i
    change Fin 6 at i
    fin_cases i <;> first | assumption | apply Ne.symm; assumption
  · intro i
    change Fin 5 at i
    fin_cases i <;> assumption
  · intro i
    change Fin 6 at i
    fin_cases i <;> first | assumption | apply Ne.symm; assumption
  · intro i
    change Fin 6 at i
    fin_cases i <;> first | assumption | apply Ne.symm; assumption
  · intro i
    change Fin 5 at i
    fin_cases i <;> assumption

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Tandem
