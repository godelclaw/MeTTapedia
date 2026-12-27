import MettapediaFourColor.LocalPortWingsRim

/-!
# Reconstruct the eight interior colours from the shared choice
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
namespace Wings
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}

def Fits (m : Label → Ink) := ∀ c i, m (base c) ≠ m (tip c i)

set_option maxHeartbeats 800000 in
theorem paint {w : Rim} (ok : Ready w) :
    ∃ m : Label → Ink, (∀ j, m (rim j) = w j) ∧ Fits m := by
  obtain ⟨p,q,a,x,qp,ap,aq,xp,xq,⟨a0,a1,a2⟩,x6,
    ⟨l,u,la,lp,ux,up,lu,⟨l2,l3,l4⟩,u4,u5,u6⟩,
    r,v,ra,rq,vx,vq,rv,⟨r0,r9,r8⟩,v8,v7,v6⟩ := ok
  let m : Label → Ink := ![p,q,a,x,l,u,r,v,w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 9]
  refine ⟨m,?_,?_⟩
  · intro j
    fin_cases j <;> rfl
  intro c
  fin_cases c <;> intro i <;> fin_cases i <;>
    first | assumption | apply Ne.symm; assumption

end Wings
end
end FourColor.Augment.Local.Port.Wheel.Parallel
