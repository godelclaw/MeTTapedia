import MettapediaFourColor.LocalPortSpinLast

/-!
# A single interior change unlocks the boundary for every length
-/
namespace FourColor.Augment.Local.Port.Vertex.Spin
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Cube Loom

theorem one_site {V : Type} {H : SimpleGraph V} {p q : V → Ink}
    (a : Vertex.Proper H p) (b : Vertex.Proper H q) (x : V)
    (t : ∀ i, p i ≠ q i ↔ i = x) : Vertex.Step H p q := by
  let s := p x + q x
  have ne : s ≠ 0 :=
    (show ∀ u v : Ink, u ≠ v → u + v ≠ 0 by decide +kernel) _ _ ((t x).mpr rfl)
  have f : Phase H p q s := by
    refine ⟨ne,b,?_⟩
    intro i
    by_cases h : p i = q i
    · exact .inl h
    · rw [(t _).mp h]
      exact .inr ((show ∀ u v : Ink, u + (u+v) = v by decide +kernel) _ _)
  exact ⟨s,ne,x,one_component a f ((t x).mpr rfl) (fun i d => by rw [(t i).mp d])⟩

def ready (x : Base) := if x = 9 then Port.Dual.Crown.ink 3 else face 0 x
def released (x : Base) := if x = 2 then capInk else ready x
def doneBase (x : Base) := if x = 0 then Port.Dual.Crown.ink 2 else released x

variable {n : ℕ}

def useBase (f : Base → Ink) : Point n → Ink := field f (segment 0) capInk

theorem ok {f : Base → Ink} (a : Sat (core ++ chosen) f)
    (b : ∀ x, f (baseEnd x) = face 0 (baseEnd x)) :
    Vertex.Proper (net n chosen) (useBase f) := by
  have w : Linked f (segment 0) := fun x => (b x).trans (joined 0 x)
  refine net_colour a ?_ ?_
  · intro j
    unfold useBase
    rw [w.span,show f ∘ baseEnd = face 0 ∘ baseEnd from funext b]
    exact (field_checks 0).2.1
  · intro x
    unfold useBase
    rw [w.see,b]
    exact (field_checks 0).2.2 x

set_option maxRecDepth 8192 in
theorem ready_ok : Vertex.Proper (net n chosen) (useBase ready) :=
  ok (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem released_ok : Vertex.Proper (net n chosen) (useBase released) :=
  ok (by decide +kernel) (by decide +kernel)

theorem location {f g : Base → Ink} {x : Base} (t : ∀ i, f i ≠ g i ↔ i = x) :
    ∀ i : Point n, useBase f i ≠ useBase g i ↔ i = foot x := by
  rintro (_|i)
  · simp [useBase,field,foot]
  rcases i with y|⟨j,y⟩
  · simpa only [foot,Option.some.injEq,Sum.inl.injEq] using
      (show useBase f (foot (n := n) y) ≠ useBase g (foot y) ↔ y = x from t _)
  · simp [useBase,field,foot]

theorem first_at : ∀ i : Point n, before 0 i ≠ useBase ready i ↔ i = foot 9 :=
  location (f := face 0) (by decide +kernel)
theorem second_at : ∀ i : Point n, useBase ready i ≠ useBase released i ↔ i = foot 2 :=
  location (by decide +kernel)
theorem last_at : ∀ i : Point n, useBase released i ≠ useBase doneBase i ↔ i = foot 0 :=
  location (by decide +kernel)

set_option maxRecDepth 8192 in
theorem finished : Vertex.Proper (source n) (useBase doneBase) := by
  have a : Vertex.Proper (net n chosen) (useBase doneBase) :=
    ok (by decide +kernel) (by decide +kernel)
  have b : ∀ i : Point n, Rim i → useBase doneBase (foot (n := n) 0) ≠ useBase doneBase i := by
    rintro _ ⟨i,rfl⟩
    exact (show ∀ j, doneBase 0 ≠ doneBase (lip j) by decide +kernel) i
  rintro _ _ (e|⟨rfl,d⟩|⟨rfl,d⟩)
  · exact a e
  · exact b _ d
  · exact (b _ d).symm

theorem escape (n : ℕ) :
    Vertex.Step (net n chosen) (before 0) (useBase ready) ∧
    Vertex.Step (net n chosen) (useBase ready) (useBase released) ∧
    (∀ i : Point n, i ≠ foot 0 → useBase released i = useBase doneBase i) ∧
    Vertex.Proper (source n) (useBase doneBase) :=
  ⟨one_site (proper limits 0) ready_ok _ first_at,
   one_site ready_ok released_ok _ second_at,
   fun i e => not_not.mp (mt (last_at i).mp e),finished⟩

end
end FourColor.Augment.Local.Port.Vertex.Spin
