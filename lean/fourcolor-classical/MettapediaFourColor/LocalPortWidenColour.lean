import MettapediaFourColor.LocalPortWidenComponents

/-!
# Extension of entire Kempe histories and exact one-phase observations
-/
namespace FourColor.Augment.Local.Port.Vertex.Widen
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {V U : Type} {K : SimpleGraph V} {J : SimpleGraph U}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

namespace Spread

variable (A : Spread H K)

def paint (p : W → Ink) : V → Ink := Binary.pair (A.send (Prod.fst ∘ p)) (A.send (Prod.snd ∘ p))

theorem old : A.paint p ∘ A.keep = p := by
  ext i <;> simp only [paint, Binary.pair, Function.comp_apply,A.back]

theorem proper : Vertex.Proper K (A.paint p) ↔ Vertex.Proper H p := by
  change Vertex.Proper K (Binary.pair _ _) ↔
    Vertex.Proper H (Binary.pair (Prod.fst ∘ p) (Prod.snd ∘ p))
  rw [Binary.proper_iff,Binary.proper_iff,A.fits]

theorem projection (ha : a ≠ 0) : bit a ∘ A.paint p = A.send (bit a ∘ p) := by
  rcases (show ∀ a : Ink, a ≠ 0 → a = ink 1 ∨ a = ink 2 ∨ a = ink 3 by decide +kernel)
    _ ha with e|e|e <;> subst a
  · rw [paint,Binary.first]
    exact congrArg A.send (funext fun i =>
      (show ∀ u : Ink, u.1 = bit (ink 1) u by decide +kernel) (p i))
  · rw [paint,Binary.second]
    exact congrArg A.send (funext fun i =>
      (show ∀ u : Ink, u.2 = bit (ink 2) u by decide +kernel) (p i))
  · have d {T : Type} (f : T → Ink) : bit (ink 3) ∘ f = (Prod.fst ∘ f) + (Prod.snd ∘ f) :=
      funext fun i => (show ∀ u : Ink, bit (ink 3) u = u.1+u.2 by decide +kernel) (f i)
    rw [d,d,A.plus]
    rfl

theorem phase (e : Phase H p q a) : Phase K (A.paint p) (A.paint q) a := by
  rw [Binary.stays (A.proper.mpr e.2.1) e.1,A.projection e.1,A.projection e.1,
    (Binary.stays e.2.1 e.1).mp e]

/-- Every legal first phase on the enlarged graph restricts to a
legal phase, including when its last field is outside the image. -/
theorem first_phase {g : V → Ink} (e : Phase K (A.paint p) g a) :
    Phase H p (g ∘ A.keep) a := by
  obtain ⟨b,hb,ab⟩ :=
    (show ∀ a : Ink, ∃ b : Ink, b ≠ 0 ∧ a ≠ b by decide +kernel) a
  have fit := Binary.read e.2.1 e.1 hb ab
  have fixed := (Binary.stays e.2.1 e.1).mp e
  rw [← fixed, A.projection e.1] at fit
  have lifted := A.restrict fit
  have h : bit a ∘ p = bit a ∘ (g ∘ A.keep) := by
    funext i
    exact (congrArg (bit a) (congrFun A.old i).symm).trans (congrFun fixed (A.keep i))
  rw [h] at lifted
  have ok : Vertex.Proper H (g ∘ A.keep) := by
    intro i j adj eq
    exact lifted adj (congrArg (bit a) eq) (congrArg (bit b) eq)
  exact (Binary.stays ok e.1).mpr h

/-- The order, multiplicities and names of all observed sites are retained. -/
theorem observe {I : Type} (z : I → W) (w : I → Ink) :
    (∃ g, Phase K (A.paint p) g a ∧ g ∘ A.keep ∘ z = w) ↔
      ∃ q, Phase H p q a ∧ q ∘ z = w := by
  refine ⟨fun ⟨g,e,h⟩ => ⟨_,A.first_phase e,h⟩,fun ⟨q,e,h⟩ => ⟨_,A.phase e,?_⟩⟩
  rw [← Function.comp_assoc,A.old,h]

theorem rounds (s : Rounds H n p q) : Rounds K n (A.paint p) (A.paint q) := by
  induction n generalizing p with
  | zero => exact congrArg A.paint (show p = q from s)
  | succ n ih =>
    obtain ⟨a,r,e,f⟩ := s
    exact ⟨_,_,A.phase e,ih f⟩

theorem route [Finite V] (ok : Vertex.Proper H p) (s : Vertex.Route H p q) :
    Vertex.Route K (A.paint p) (A.paint q) := by
  obtain ⟨n,t⟩ := Binary.collect ok s
  exact (A.rounds t).route (A.proper.mpr ok)

end Spread

end
end FourColor.Augment.Local.Port.Vertex.Widen
