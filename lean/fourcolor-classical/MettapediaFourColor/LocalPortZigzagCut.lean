import MettapediaFourColor.LocalPortZigzagBelt

/-!
# The exposed edges after taking one ring
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

variable {V : Type} {G : SimpleGraph V} {k n : ℕ} {C : Frame G (Fin k)}

variable [Fintype V] [DecidableRel G.Adj]

theorem Hoop.sole (h : Hoop G k) (g : Geometry G)
    {t} {x} (e : G.Adj (h.atV t) x) (away : ∀ i, x ≠ h.atV i) :
    x = h.out t := by
  rcases t with ⟨b,i⟩
  cases b
  · have all := list_three g (h.spoke _) (h.diag i) (h.rung i).symm
      (h.away _ _) (h.away _ _) (fun a => next_ne h.width i (Prod.mk.inj (h.inj a)).2)
    exact (all x e).resolve_right (not_or.mpr ⟨away _,away _⟩)
  obtain ⟨j,rfl⟩ := (finRotate k).surjective i
  have all := list_three g (h.spoke _) (h.diag j).symm (h.rung _)
    (h.away _ _) (h.away _ _) (fun a => next_ne h.width j (Prod.mk.inj (h.inj a)).2.symm)
  exact (all x e).resolve_right (not_or.mpr ⟨away _,away _⟩)

namespace Belt
variable (h : Belt C (n + 1))

def advance (g : Geometry G) : Frame G (Fin k) where
  side := h.inside
  src t := if t.1 then h.row 0 (false,t.2) else C.src (false,t.2)
  dst t := if t.1 then h.row 1 (true,t.2) else C.dst (false,t.2)
  near := by
    rintro ⟨b,i⟩
    cases b
    · exact .inl (C.near _)
    exact .inr ⟨_,rfl⟩
  far := by
    rintro ⟨b,i⟩
    cases b
    · change ¬h.inside (C.dst (false,i))
      rw [← h.stop]
      exact h.beyond (by omega) le_rfl _
    exact h.beyond (by decide : 0 < 1) (by omega) _
  edge := by
    rintro ⟨b,i⟩
    cases b
    · exact C.edge _
    exact h.wire 0 (by omega) i
  unique := by
    rintro ⟨b,i⟩ ⟨c,j⟩ u v
    cases b <;> cases c
    · exact C.unique (false,i) (false,j) u v
    · change C.src (false,i) = h.row 0 (false,j) at u
      exact (h.fresh 0 (Nat.zero_le _) (false,j) (u ▸ C.near (false,i))).elim
    · change h.row 0 (false,i) = C.src (false,j) at u
      exact (h.fresh 0 (Nat.zero_le _) (false,i) (u.symm ▸ C.near (false,j))).elim
    have := (h.first.inj (show h.first.atV (false,i) = h.first.atV (false,j) from u))
    exact Prod.ext rfl (Prod.mk.inj this).2
  cover := by
    intro x y a b e
    rcases a with old|⟨⟨s,i⟩,rfl⟩
    · obtain ⟨⟨s,i⟩,rfl,rfl⟩ := C.cover x y old (fun t => b (.inl t)) e
      cases s
      · exact ⟨(false,i),rfl,rfl⟩
      exact (b (.inr ⟨(true,i),h.start i⟩)).elim
    have eq := h.first.sole g (t := (s,i)) e (fun t w => b (.inr ⟨t,w.symm⟩))
    cases s
    · exact ⟨(true,i),rfl,eq.symm⟩
    exact (b (.inl (eq.symm ▸ C.near (true,i)))).elim

end Belt

end Zigzag

end
end FourColor.Augment.Local.Port.Height
