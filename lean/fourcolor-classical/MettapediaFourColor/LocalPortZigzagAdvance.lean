import MettapediaFourColor.LocalPortZigzagFill

/-!
# Advancing one cap and retaining the opposite field
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

variable {V : Type} {G : SimpleGraph V} {k : ℕ} {C D : Frame G (Fin k)}
  {w : Rails.Word (Fin k)} {f : Sym2 V → Ink}

structure Extend (C D : Frame G (Fin k)) extends Hoop G k where
  beyond : ∀ i, ¬C.side (atV i)
  growth : ∀ x, D.side x ↔ C.side x ∨ ∃ i, atV i = x
  enter : ∀ i, out (true,i) = C.src (true,i) ∧ atV (true,i) = C.dst (true,i)
  leave : ∀ i, out (false,i) = D.dst (true,i) ∧ atV (false,i) = D.src (true,i)
  farCap : ∀ i, C.src (false,i) = D.src (false,i) ∧ C.dst (false,i) = D.dst (false,i)

def banks (l r : Fin k → Colour) : Rails.Word (Fin k) := fun i =>
  if i.1 then l i.2 else r i.2

namespace Extend
variable (h : Extend C D)

include h in
theorem clear (i) : ¬C.side (D.dst i) :=
  fun t => D.far i ((h.growth _).mpr (.inl t))

include h in
theorem prime (s : Shows C f w) (u : Fin k → Colour) :
    ∃ t, (∀ x, C.side x → ∀ y, t s(x,y) = f s(x,y)) ∧
      Shows D t (banks u (fun i => w (false,i))) ∧
      ∀ i, t s(h.out i,h.atV i) = shade (banks (fun j => w (true,j)) u i) := by
  let a := fun i => s(D.src (true,i),D.dst (true,i))
  have inj : Function.Injective a := fun i j eq => (Prod.mk.inj ((D.inj _ _).mp eq)).2
  let t := Function.extend a (shade ∘ u) f
  have keep (x) (l : C.side x) (y) : t s(x,y) = f s(x,y) := by
    apply Function.extend_apply'
    rintro ⟨i,e⟩
    rcases Sym2.eq_iff.mp e with z|z
    · exact h.beyond (false,i) (by rwa [(h.leave i).2,z.1])
    exact h.clear _ (z.2.symm ▸ l)
  have read (i) : t (a i) = shade (u i) := inj.extend_apply _ _ _
  refine ⟨t,keep,?_,?_⟩
  · rintro ⟨b,i⟩
    cases b
    · rw [← (h.farCap i).1,← (h.farCap i).2,keep _ (C.near _),s]
      rfl
    exact read i
  rintro ⟨b,i⟩
  cases b
  · rw [(h.leave i).1,(h.leave i).2,Sym2.eq_swap]
    exact read i
  rw [(h.enter i).1,(h.enter i).2,keep _ (C.near _),s]
  rfl

end Extend

end Zigzag

end
end FourColor.Augment.Local.Port.Height
