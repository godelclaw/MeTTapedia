import MettapediaFourColor.LocalSaddle
import MettapediaFourColor.LocalMaximum

/-!
# Opposite sides of a pass

Label the fields of energy below n, with the same label on neighbours.
Two such fields of different labels differing by two turns must change
at adjacent sites. The two intermediate fields have energy exactly n.
This only uses the two values of a sign and cubic degree.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n : ℕ} {s t : V → F2} {x y b : V}

abbrev Low (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (s : V → F2) :=
  (edges G s).card < n

structure Labels (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) where
  side : (V → F2) → Prop
  same : ∀ {s x}, Low G n s → Low G n (turn s x) → (side s ↔ side (turn s x))

variable {a : Labels G n}

/-- Two low fields separated by one intermediate field, with different labels. -/
structure Pass (a : Labels G n) (s t : V → F2) (x y : V) : Prop where
  left : Low G n s
  right : Low G n t
  diff : ¬ (a.side s ↔ a.side t)
  mid : turn s x = turn t y

namespace Pass

theorem rev (h : Pass a s t x y) : Pass a t s y x :=
  ⟨h.right,h.left,fun e => h.diff e.symm,h.mid.symm⟩

theorem swap (h : Pass a s t x y) : Pass a s t y x := by
  refine ⟨h.left,h.right,h.diff,?_⟩
  have e := congrArg (fun r => turn r x) h.mid
  rw [twice] at e
  rw [e,commute t,twice]

theorem ne (h : Pass a s t x y) : x ≠ y := by
  rintro rfl
  have d := congrArg (fun r => turn r x) h.mid
  rw [twice,twice] at d
  exact h.diff (by rw [d])

theorem high (h : Pass a s t x y) : ¬Low G n (turn s x) := by
  intro l
  have r := a.same h.left l
  rw [h.mid] at l r
  exact h.diff (r.trans (a.same h.right l).symm)

theorem cold (g : Geometry G) (h : Pass a s t x y) : ¬Hot G s x :=
  fun k => h.high ((drop g k).trans h.left)

theorem up (g : Geometry G) (h : Pass a s t x y) : Hot G (turn s x) x :=
  (alternative g s x).resolve_left (h.cold g)

theorem block (g : Geometry G) (h : Pass a s t x y) : ¬ Hot G s y :=
  h.swap.cold g

theorem contact (g : Geometry G) (h : Pass a s t x y) :
    (req G (turn s x)).Adj x y := by
  by_contra no
  have u := h.rev.up g
  rw [← h.mid] at u
  have v := untouched u h.ne.symm no
  rw [twice] at v
  exact h.block g v

theorem adjacent (g : Geometry G) (h : Pass a s t x y) : G.Adj x y := (h.contact g).1

theorem covered (g : Geometry G) (h : Pass a s t x y) :
    ∃ b, (req G s).Adj y b := by
  obtain ⟨i,j,e,f,d⟩ := h.rev.up g
  rw [← h.mid] at e f
  by_cases w : i = x
  · exact ⟨j,(remote h.ne.symm (w ▸ d.symm : j ≠ x)).mp f⟩
  exact ⟨i,(remote h.ne.symm w).mp e⟩

theorem height (g : Geometry G) (h : Pass a s t x y) :
    (edges G (turn s x)).card = n := by
  obtain ⟨b,e⟩ := h.swap.covered g
  exact le_antisymm ((matched_cost g e).trans h.left) (le_of_not_gt h.high)

end Pass
end
end FourColor.Augment.Local
