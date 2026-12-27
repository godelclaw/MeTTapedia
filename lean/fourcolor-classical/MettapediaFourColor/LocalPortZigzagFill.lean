import MettapediaFourColor.LocalPortZigzagHoop

/-!
# A ring transfer extends one actual field
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

theorem Hoop.fill (h : Hoop G k) (g : Geometry G)
    {f : Sym2 V → Ink} {w : Rails.Word (Fin k)}
    (spokes : ∀ i, f s(h.out i, h.atV i) = shade (w i))
    (pass : Row (readBank w true) (readBank w false)) :
    ∃ t, (∀ x, (∀ i, x ≠ h.atV i) → ∀ y, t s(x,y) = f s(x,y)) ∧
      ∀ i, sound G t (h.atV i) := by
  obtain ⟨a,z,hz⟩ := labels (fun i => w (true,i)) (fun i => w (false,i)) pass
  let t := h.install f a z
  have sp (i) : t s(h.atV i,h.out i) = shade (w i) := by
    unfold t
    rw [Sym2.eq_swap,h.outside f a z (h.away i),spokes]
  have rung (i) : t s(h.atV (false,i),h.atV (true,i)) = shade (z i) :=
    h.inside f a z (true,i)
  have diag (i) : t s(h.atV (false,i),h.atV (true,finRotate k i)) =
      shade (a (finRotate k i)) := h.inside f a z (false,i)
  refine ⟨t,fun _ e => h.outside f a z e,?_⟩
  rintro ⟨b,i⟩
  cases b with
  | false =>
    exact sound_three g (h.spoke _) (h.diag i) (h.rung i).symm
      (h.away _ _) (h.away _ _)
      (fun e => next_ne h.width i (Prod.mk.inj (h.inj e)).2)
      (sp _) (diag i) (rung i) (hz i).2
  | true =>
    obtain ⟨j,rfl⟩ := (finRotate k).surjective i
    exact sound_three g (h.diag j).symm (h.spoke _) (h.rung _)
      (h.away _ _).symm
      (fun e => next_ne h.width j (Prod.mk.inj (h.inj e)).2.symm)
      (h.away _ _) (by rw [Sym2.eq_swap]; exact diag j)
      (sp _) (by rw [Sym2.eq_swap]; exact rung _) (hz _).1

end Zigzag

end
end FourColor.Augment.Local.Port.Height
