import MettapediaFourColor.LocalPortZigzagStack

/-!
# Exclusion of a long stack at any width, without specifying either cap
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

variable {k n : ℕ} {l : Ribbon}

theorem chart (e : l.length = k) : ∃ f : Fin k → Colour, l = List.ofFn f := by
  subst k
  exact ⟨l.get,(List.ofFn_get _).symm⟩

variable {V : Type} {G : SimpleGraph V} {C : Frame G (Fin k)}
  {w : Rails.Word (Fin k)}

theorem Stack.hole (b : Stack C n) : ∃ x y, G.Adj x y ∧ ¬C.side x ∧ ¬C.side y := by
  cases b with
  | last h =>
    let i := (⟨0,by have := h.width; omega⟩ : Fin k)
    have notin (t) : ¬C.side (h.atV t) := by rw [(h.enter t).2]; exact C.far t
    exact ⟨_,_,h.rung i,notin _,notin _⟩
  | step h _ =>
    let i := (⟨0,by have := h.width; omega⟩ : Fin k)
    exact ⟨_,_,h.rung i,h.beyond _,h.beyond _⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem Stack.complete (b : Stack C n) (g : Geometry G)
    (s : Supplies C w) (t : Passage n (readBank w true) (readBank w false)) :
    TaitColorable G := by
  induction b generalizing w with
  | last h =>
    cases t with
    | step z y => cases y; exact h.colour g s z
  | step h _ ih =>
    cases t with
    | step z y =>
      obtain ⟨u,e⟩ := chart (k := k) (z.perm.length_eq.symm.trans List.length_ofFn)
      rw [e] at z y
      exact ih (h.supply g s z) y

/-- A single zero anywhere on the inside supplies both caps.
No boundary word or colouring of either cap is assumed. -/
theorem Stack.colour (b : Stack C n) (g : Geometry G) (p : Apart C)
    (wide : 5 ≤ k) (long : k * (k - 1) ≤ n)
    (one : ∀ i j, G.Adj i j → ∃ f, Single G i j f) : TaitColorable G := by
  obtain ⟨i,j,e,r,s⟩ := b.hole
  obtain ⟨f,h⟩ := one i j e
  obtain ⟨w,z,t⟩ := cross g p wide (cap_of_single C h r s) n long
  exact b.complete g z t

theorem Stack.gain (b : Stack C n) (g : Geometry G) (p : Apart C)
    (wide : 5 ≤ k) (long : k * (k - 1) ≤ n)
    (one : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {q : V → F2} {D : Finset V} (a : Narrow G q D) : ∃ v, Better G q v :=
  gain_of_tait g a (b.colour g p wide long one)

end Zigzag

end
end FourColor.Augment.Local.Port.Height
