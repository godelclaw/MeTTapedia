import MettapediaFourColor.LocalPortDuplexTranslate

/-!
# Two pairs of fields reach a common six-ring word
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Duplex
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore RimWord Port.Dual.Moment
variable {W : Type} {G H : SimpleGraph W} {x y i j : W} {p q r : W → Ink}
  {a b c d e f t : Ink} {z : Fin 6 → W} {S : Finset (W → Ink)}
  {w : Word 6}

def Reaches (A B : Finset (W → Ink)) (e : Ink) :=
  ∃ p ∈ A, ∃ q ∈ B, ∃ r ∈ B, q ≠ r ∧ Line p q e ∧ Line q r e

variable [Fintype W] [G.LocallyFinite] {R : Data G}

variable (l : Block G R x y z S)
include l

theorem side_exit (m : Names a b c d) :
    Reaches (fibre S x y z (sideWord a b c d) d d) (fibre S x y z (goal a b c d) d d)
      (a + b) := by
  obtain ⟨p,hp,q,hq,k,g,_⟩ := right_pair l m
  obtain ⟨f,s⟩ := right_choice m
  obtain ⟨j,n,t,r,hr,u⟩ := move l.patch l.cl hp (nz m.ab) f
  rcases s j n t with v|v
  · rw [v] at hr
    obtain ⟨i,w,a,b⟩ := parallel l.cl hp hq hr (nz m.ab) g u k
    exact ⟨p,hp,r,hr,i,w,a,u,b⟩
  rw [v] at hr
  obtain ⟨i,_,_,w⟩ := at_fibre.mp hr
  exact (forbidden l m.abdc i w).elim

theorem cycle_exit (m : Names a b c d) :
    Reaches (fibre S x y z (cycleWord a b c) d d) (fibre S x y z (goal a b c d) d d)
      (a + d) := by
  obtain ⟨p,hp,q,hq,k,g,rigid⟩ := left_pair l m
  obtain ⟨f,s⟩ := left_choice m
  obtain ⟨j,n,t,r,hr,u⟩ := move l.patch l.cl hp (nz m.ad) f
  rcases s j n t with v|v
  · rw [v] at hr
    obtain ⟨i,w,a,b⟩ := parallel l.cl hp hq hr (nz m.ad) g u k
    exact ⟨p,hp,r,hr,i,w,a,u,b⟩
  rw [v] at hr
  obtain ⟨i,bx,by',w⟩ := at_fibre.mp hr
  obtain ⟨_,ix,iy,pp⟩ := at_fibre.mp hp
  have keep_r := l.attach_y i (by rw [by',w]; exact ⟨m.ad.symm,m.cd.symm,m.bd.symm,m.ad.symm⟩)
  have f : r ∘ cap z y = p ∘ cap z y := by
    funext j
    fin_cases j
    · exact (congrFun w 0).trans (congrFun pp 0).symm
    · exact (congrFun w 1).trans (congrFun pp 1).symm
    · exact (congrFun w 2).trans (congrFun pp 2).symm
    · exact (congrFun w 3).trans (congrFun pp 3).symm
    exact by'.trans iy.symm
  have x := rigid r keep_r (bx.trans ix.symm) f u
  exact (m.bc (congrFun (pp.symm.trans (x.symm.trans w)) 4)).elim

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
