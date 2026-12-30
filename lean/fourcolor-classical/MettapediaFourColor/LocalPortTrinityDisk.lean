import MettapediaFourColor.LocalPortTrinityRows

/-!
# Seven surviving sectors of the four-site disk
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Trinity
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {x y h t : V} {b : Fin 7 → V}

namespace Rows

variable (f : Rows R x y h b t)
include f

theorem sectors (i : Fin 7) :
    ∃ v, patch x y h b v ∧ Corner R v (boundary b t (i+1)) (boundary b t i) := by
  have mx : patch x y h b x := .inl (.inl rfl)
  have my : patch x y h b y := .inl (.inr (.inl rfl))
  have mz : patch x y h b (b 2) := .inl (.inr (.inr rfl))
  have mh : patch x y h b h := .inr rfl
  fin_cases i
  exacts [⟨_,mh,f.core.c.order 4⟩,⟨_,mx,f.core.a.order 2⟩,
    ⟨_,mz,f.cap.order 1⟩,⟨_,mz,f.cap.order 2⟩,
    ⟨_,my,f.core.b'.order 3⟩,⟨_,mh,f.core.c.order 2⟩,⟨_,mh,f.core.c.order 3⟩]

theorem account (v a d : V) (mem : patch x y h b v) (off : ¬patch x y h b a)
    (out : ¬patch x y h b d) (c : Corner R v d a) :
    ∃ i, boundary b t i = a ∧ boundary b t (i+1) = d := by
  have ax : ¬a = x := fun e => off (.inl (.inl e))
  have ay : ¬a = y := fun e => off (.inl (.inr (.inl e)))
  have az : ¬a = b 2 := fun e => off (.inl (.inr (.inr e)))
  have ah : ¬a = h := fun e => off (.inr e)
  have dx : ¬d = x := fun e => out (.inl (.inl e))
  have dy : ¬d = y := fun e => out (.inl (.inr (.inl e)))
  have dz : ¬d = b 2 := fun e => out (.inl (.inr (.inr e)))
  have dh : ¬d = h := fun e => out (.inr e)
  rcases mem with ((rfl|rfl|rfl)|rfl)
  · obtain ⟨j,l,r⟩ := f.core.a.account c
    fin_cases j
    exacts [(ay l.symm).elim,(ah l.symm).elim,⟨1,l,r⟩,(dz r.symm).elim,(az l.symm).elim]
  · obtain ⟨j,l,r⟩ := f.core.b'.account c
    fin_cases j
    exacts [(ah l.symm).elim,(ax l.symm).elim,(az l.symm).elim,⟨4,l,r⟩,(dh r.symm).elim]
  · obtain ⟨j,l,r⟩ := f.cap.account c
    fin_cases j
    exacts [(ax l.symm).elim,⟨2,l,r⟩,⟨3,l,r⟩,(dy r.symm).elim,(ay l.symm).elim]
  obtain ⟨j,l,r⟩ := f.core.c.account c
  fin_cases j
  exacts [(ax l.symm).elim,(ay l.symm).elim,⟨5,l,r⟩,⟨6,l,r⟩,⟨0,l,r⟩,(dx r.symm).elim]

theorem star (v) (a : patch x y h b v) : v = x ∨ G.Adj x v := by
  rcases a with ((rfl|rfl|rfl)|rfl)
  exacts [.inl rfl,.inr (f.core.a.spoke 0),.inr (f.core.a.spoke 4),.inr (f.core.a.spoke 1)]

end Rows

theorem turn (b : Fin 7 → V) (t : V) :
    rim b t = fun i => boundary b t (-i) := by
  funext i
  fin_cases i <;> rfl

end
end FourColor.Augment.Local.Port.Dual.Moment.Trinity
