import MettapediaFourColor.LocalPortThreeFivesBinary

/-!
# Two barriers and one bit per Kempe component
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p q : W → Ink}
  {a b : Ink} {i j k : Fin 6}

open Vertex


open Binary

def field (p : W → Ink) (d : Ink) (c : W → Bool) (x : W) : Ink :=
  if c x then p x + d else p x

/-- All rim vertices stay put. Vertices of a common component must agree. -/
structure Phase (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W)
    (d : Ink) (c : W → Bool) : Prop where
  fixed : ∀ i, c (z i) = false
  share : ∀ ⦃x y⦄, (chains H p d).Adj x y → c x = c y

def Walls (H : SimpleGraph W) (q : W → Ink) (a b : Ink) (U V : W → Prop) :=
  (∀ ⦃x y⦄, (chains H q a).Adj x y → U x → U y) ∧
  (∀ ⦃x y⦄, (chains H q b).Adj x y → V x → V y) ∧
  (∀ ⦃x y⦄, H.Adj x y → U x → V y → q x = a → q y ≠ b)

/-- A clause excludes at most two specified bit values together.
Both orientations of each edge are tested. -/
def ban (H : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) (d a b : Ink)
    (U V : W → Prop) (s t : Literal W) : Prop :=
  let x := s.1
  let y := t.1
  let X := if s.2 then p x + d else p x
  let Y := if t.2 then p y + d else p y
  ((∃ i, z i = x) ∧ s.2 = true) ∨
    (chains H p d).Adj x y ∧ s.2 ≠ t.2 ∨
    H.Adj x y ∧ ((X + Y = a ∧ U x ∧ ¬U y) ∨
      (X + Y = b ∧ V x ∧ ¬V y) ∨ (U x ∧ V y ∧ X = a ∧ Y = b))

variable {U V : W → Prop} {d : Ink} {c : W → Bool}

theorem reads_iff :
    Reads (ban H p z d a b U V) c ↔
      Phase H p z d c ∧ Walls H (field p d c) a b U V := by
  constructor
  · intro h
    refine ⟨⟨fun i => ?_, fun x y e => ?_⟩,fun x y e u => ?_,fun x y e v => ?_,
      fun x y e u v r t => ?_⟩
    · exact Bool.eq_false_iff.mpr fun w => h _ (z i) (.inl ⟨⟨i,rfl⟩,w⟩)
    · exact Classical.byContradiction fun ne => h _ _ (.inr (.inl ⟨e,ne⟩))
    · exact Classical.byContradiction fun no =>
        h _ _ (.inr (.inr ⟨e.1,.inl ⟨e.2,u,no⟩⟩))
    · exact Classical.byContradiction fun no =>
        h _ _ (.inr (.inr ⟨e.1,.inr (.inl ⟨e.2,v,no⟩)⟩))
    exact h _ _ (.inr (.inr ⟨e,.inr (.inr ⟨u,v,r,t⟩)⟩))
  rintro ⟨h,l,r,j⟩ x y (⟨⟨i,e⟩,bad⟩|⟨e,ne⟩|⟨e,⟨a,u,no⟩|⟨b,v,no⟩|⟨u,v,w,t⟩⟩)
  · change z i = x at e
    subst x
    exact Bool.false_ne_true ((h.fixed i).symm.trans bad)
  · exact ne (h.share e)
  · exact no (l ⟨e,a⟩ u)
  · exact no (r ⟨e,b⟩ v)
  exact j e u v w t

theorem Phase.route [Finite W] (h : Phase H p z d c) (ok : Vertex.Proper H p) (nz : d ≠ 0) :
    Vertex.Route H p (field p d c) := by
  apply Vertex.translate ok nz
  · intro x
    unfold field
    split <;> simp
  intro x y e
  have share : p x + p y = d → c x = c y := fun v => h.share ⟨e,v⟩
  exact (show ∀ x y d : Ink, ∀ s t : Bool, x ≠ y → (x+y = d → s = t) →
    (x+y = d ↔ (if s then x+d else x)+(if t then y+d else y) = d)
      by decide +kernel) _ _ _ _ _ (ok e) share

theorem Phase.rim (h : Phase H p z d c) : field p d c ∘ z = p ∘ z := by
  funext i
  simp [field,h.fixed]

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
