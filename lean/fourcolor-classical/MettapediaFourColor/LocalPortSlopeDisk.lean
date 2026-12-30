import MettapediaFourColor.LocalPortSlopeRows

/-!
# The eight surviving sectors
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {x y h r s : V} {b : Fin 7 → V}

namespace Rows

variable (f : Rows R x y h b r s)
include f

theorem sectors (i : Fin 8) :
    ∃ v, patch x y h b v ∧ Corner R v (boundary b r s (i+1)) (boundary b r s i) := by
  have mx : patch x y h b x := .inl (.inl rfl)
  have my : patch x y h b y := .inl (.inr (.inl rfl))
  have mh : patch x y h b h := .inl (.inr (.inr rfl))
  have mj : patch x y h b (b 4) := .inr rfl
  fin_cases i
  exacts [⟨_, mh, f.core.c.order 4⟩, ⟨_, mx, f.core.a.order 2⟩,
    ⟨_, mx, f.core.a.order 3⟩, ⟨_, my, f.core.b'.order 2⟩,
    ⟨_, mj, f.cap.order 1⟩, ⟨_, mj, f.cap.order 2⟩,
    ⟨_, mj, f.cap.order 3⟩, ⟨_, mh, f.core.c.order 3⟩]

theorem account (v a d : V) (mem : patch x y h b v) (off : ¬patch x y h b a)
    (out : ¬patch x y h b d) (c : Corner R v d a) :
    ∃ i, boundary b r s i = a ∧ boundary b r s (i+1) = d := by
  have ax : ¬a = x := fun e => off (.inl (.inl e))
  have ay : ¬a = y := fun e => off (.inl (.inr (.inl e)))
  have ah : ¬a = h := fun e => off (.inl (.inr (.inr e)))
  have aj : ¬a = b 4 := fun e => off (.inr e)
  have dx : ¬d = x := fun e => out (.inl (.inl e))
  have dy : ¬d = y := fun e => out (.inl (.inr (.inl e)))
  have dh : ¬d = h := fun e => out (.inl (.inr (.inr e)))
  have dj : ¬d = b 4 := fun e => out (.inr e)
  rcases mem with ((rfl|rfl|rfl)|rfl)
  · obtain ⟨j, l, p⟩ := f.core.a.account c
    fin_cases j
    exacts [(ay l.symm).elim, (ah l.symm).elim, ⟨1, l, p⟩, ⟨2, l, p⟩, (dy p.symm).elim]
  · obtain ⟨j, l, p⟩ := f.core.b'.account c
    fin_cases j
    exacts [(ah l.symm).elim, (ax l.symm).elim, ⟨3, l, p⟩, (dj p.symm).elim, (aj l.symm).elim]
  · obtain ⟨j, l, p⟩ := f.core.c.account c
    fin_cases j
    exacts [(ax l.symm).elim, (ay l.symm).elim, (aj l.symm).elim,
      ⟨7, l, p⟩, ⟨0, l, p⟩, (dx p.symm).elim]
  obtain ⟨j, l, p⟩ := f.cap.account c
  fin_cases j
  exacts [(ay l.symm).elim, ⟨4, l, p⟩, ⟨5, l, p⟩, ⟨6, l, p⟩, (dh p.symm).elim, (ah l.symm).elim]

theorem star (v) (a : patch x y h b v) : v = y ∨ G.Adj y v := by
  rcases a with ((rfl|rfl|rfl)|rfl)
  exacts [.inr (f.core.b'.spoke 1), .inl rfl, .inr (f.core.b'.spoke 0), .inr (f.core.b'.spoke 4)]

end Rows

theorem turn (b : Fin 7 → V) (r s : V) :
    rim b r s = fun i => boundary b r s (-i) := by
  let f : Fin 8 → Fin 8 := ![0, 7, 6, 5, 4, 3, 2, 1]
  have flip : ∀ i : Fin 8, f i = -i := by unfold f; decide +kernel
  have move : rim b r s = boundary b r s ∘ f := by
    funext i
    have slots : ∀ i : Fin 8, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨
        i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by decide +kernel
    rcases slots i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [move, show f = (fun i => -i) from funext flip]
  rfl


end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
