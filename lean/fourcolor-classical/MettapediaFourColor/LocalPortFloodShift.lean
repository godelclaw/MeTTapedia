import MettapediaFourColor.LocalPortSeparate

/-!
# Recolouring a punctured graph while retaining every edge comparison
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

/-- A single field records both inequality constraints on live edges
and equality constraints through the part being contracted. -/
def Preserves (J : SimpleGraph W) (p q : W → Ink) :=
  ∀ ⦃x y⦄, J.Adj x y → (q x = q y ↔ p x = p y)

theorem Preserves.refl : Preserves J p p := fun _ _ _ => Iff.rfl

theorem turn_mask {a : Ink} {b : W → F2} (flat : Flat J p a b) :
    Preserves J p (paint p a b) := by
  intro i j e
  have act := flat e
  unfold paint
  exact (show ∀ x y c : Ink, ∀ u v : F2, (bit c x = bit c y → u = v) →
    ((if u = 0 then x else x + c) = (if v = 0 then y else y + c) ↔ x = y)
    by decide +kernel) _ _ _ _ _ act

variable {k : ℕ} [NeZero k] {z : Fin k → W} {i j l r : Fin k}

theorem split (pl : PlanarCuts J z) (u : i < j) (v : j < l) (w : l < r)
    {a : Ink} (d : bit a (p (z i)) ≠ bit a (p (z j))) :
    ∃ b, Flat J p a b ∧ (b (z i) ≠ b (z l) ∨ b (z j) ≠ b (z r)) := by
  have f : Flat J p a (bit a ∘ p) := fun _ _ _ e => e
  obtain ⟨x,y,⟨_,b,t,s⟩,apart⟩ := pl.distinguish (pl.restrict f) (i := i) (l := j) d
  refine ⟨b,t,?_⟩
  by_contra! h
  have eq (m n : Fin k) (e : b (z m) = b (z n)) : between x y m ↔ between x y n := by
    rw [← s,← s,e]
  have left := eq _ _ h.1
  have := eq _ _ h.2
  unfold FourColor.Augment.Local.Port.Dual.between at *
  omega

theorem release (pl : PlanarCuts J z) (u : i < j) (v : j < l) (w : l < r) :
    ∃ q, Preserves J p q ∧ ∃ c : Ink,
      q (z i) ≠ c ∧ q (z j) ≠ c ∧ q (z l) ≠ c ∧ q (z r) ≠ c := by
  by_cases sparse : ∃ c : Ink, p (z i) ≠ c ∧ p (z j) ≠ c ∧ p (z l) ≠ c ∧ p (z r) ≠ c
  · exact ⟨p,.refl,sparse⟩
  let a := p (z i) + p (z l)
  have e := (show ∀ x y t f : Ink, (¬ ∃ c, x ≠ c ∧ y ≠ c ∧ t ≠ c ∧ f ≠ c) →
      bit (x+t) x ≠ bit (x+t) y ∧ x+t = y+f by decide +kernel) _ _ _ _ sparse
  obtain ⟨b,f,d⟩ := split pl u v w e.1
  let q := paint p a b
  refine ⟨q,turn_mask f,?_⟩
  have step (x y : W) (ne : b x ≠ b y) (t : a = p x + p y) : q x = q y := by
    simp only [q,paint,t]
    exact (show ∀ X Y : Ink, ∀ U V : F2, U ≠ V →
      (if U = 0 then X else X + (X + Y)) = (if V = 0 then Y else Y + (X + Y))
      by decide +kernel) _ _ _ _ ne
  apply (show ∀ x y t f : Ink, x = t ∨ y = f → ∃ c, x ≠ c ∧ y ≠ c ∧ t ≠ c ∧ f ≠ c
    by decide +kernel) _ _ _ _
  exact d.imp (fun ne => step _ _ ne rfl) (fun ne => step _ _ ne e.2)

end Flood

end
end FourColor.Augment.Local.Port.Height
