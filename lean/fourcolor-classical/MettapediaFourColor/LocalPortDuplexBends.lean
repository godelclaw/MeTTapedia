import MettapediaFourColor.LocalPortDuplexPartners

/-!
# Two exits from a common named word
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
variable [Fintype W] [G.LocallyFinite] {R : Data G}

variable (l : Block G R x y z S)
include l

theorem left_step (m : Names a b c d) (hp : p ∈ fibre S x y z (seed c b a) d d) :
    let q := bendLeft G x y z c a p
    q ∈ slice G x (keep (holeAt G x) S) (turn (cap z y)) a d b c d 1 ∧
      q ∈ fibre S x y z (cycleWord a b c) d d := by
  have mc : Names c b a d := ⟨m.bc.symm,m.ac.symm,m.cd,m.ab.symm,m.bd,m.ad⟩
  obtain ⟨u,n⟩ := first_row l mc hp
  obtain ⟨e,j,v,g⟩ := step l.small u n
  rw [even l mc hp,zero_add] at g
  obtain ⟨_,i,_,h⟩ := at_fibre.mp hp
  have t := j.trans i
  have last : p (z 5) = a := congrFun h 5
  have near : z 5 ∈ piece G (sites x p c a) (cap z y 0) := by
    have r : sites x p c a (z 5) := ⟨(l.patch.free 5).1,.inr last⟩
    have s : sites x p c a (cap z y 0) := ⟨(l.patch.free 0).1,.inl n.first⟩
    exact (member s).mpr ⟨r,same (l.patch.ring 5).2.2.2.2 r s⟩
  refine ⟨mem_slice.mpr ⟨e,t,v,g⟩,at_fibre.mpr ⟨(Binary.Restore.mem.mp e).1,t,v.gap,?_⟩⟩
  funext k
  fin_cases k
  · exact v.second
  · exact v.left
  · exact v.right
  · exact v.first
  · exact (holds m.bc m.ab.symm).mpr (congrFun h 4)
  change trade p c a (piece G (sites x p c a) (cap z y 0)) (z 5) = c
  rw [trade,ite_eq_left near,last,Equiv.swap_apply_right]

theorem right_pair (m : Names a b c d) :
    CompleteRow G S x y z (sideWord a b c d) d (a + b) := by
  obtain ⟨p,h,q,j,k⟩ := seeds l m
  obtain ⟨i,u⟩ := right_step l m h
  obtain ⟨o,v⟩ := right_step l m j
  rw [twin m,add_comm]
  exact finish_row (reverse l.small).turn (fun _ _ g => aligned (backward g))
    i o u v ((return_rotor G x (fun i => cap z y (2-i)) a d).injective.ne k)

theorem left_pair (m : Names a b c d) :
    CompleteRow G S x y z (cycleWord a b c) d (a + d) := by
  have mc : Names c b a d := ⟨m.bc.symm,m.ac.symm,m.cd,m.ab.symm,m.bd,m.ad⟩
  obtain ⟨p,h,q,j,k⟩ := seeds l mc
  obtain ⟨i,u⟩ := left_step l m h
  obtain ⟨o,v⟩ := left_step l m j
  exact finish_row l.small.turn (fun _ _ g => aligned g)
    i o u v ((return_rotor G x (cap z y) c a).injective.ne k)

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
