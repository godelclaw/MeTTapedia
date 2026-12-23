import MettapediaFourColor.LocalPortStretch

/-!
# Restriction of whole-component repairs

One auxiliary exchange may split into several disjoint components
on the source graph. Retain all of them. The projected history has
the specified endpoints even when the map on vertices is not injective.
-/
namespace FourColor.Augment.Local.Port.Vertex
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V W : Type} [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
  {p q : W → Ink}

theorem restrict (f : V → W) (map : ∀ ⦃x y⦄, G.Adj x y → H.Adj (f x) (f y))
    (ok : Proper H p) (e : Route H p q) : Route G (p ∘ f) (q ∘ f) := by
  induction e with
  | refl => exact .refl
  | @tail r q path step ih =>
    obtain ⟨a,nz,i,rfl⟩ := step
    have d := route_proper ok path
    refine ih.trans (translate (a := a) (fun _ _ h => d (map h)) nz ?_ ?_)
    · intro x
      simp only [Function.comp_apply,flip]
      split
      · exact .inr rfl
      exact .inl rfl
    intro x y h
    exact (flip_at (r := i) d (map h)).2

end
end FourColor.Augment.Local.Port.Vertex

namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k l : ℕ} [NeZero k] [NeZero l] {W : Type} {H : SimpleGraph W} {z : Fin k → W}
namespace Insertion
variable (I : Insertion k l)

def graph (H : SimpleGraph W) (z : Fin k → W) := traced (base H l) (I.trace z)

omit [NeZero k] in
theorem map {x y : W} (z : Fin k → W) (e : H.Adj x y) :
    (I.graph H z).Adj (.inl x) (.inl y) := .inl ⟨_,_,e,rfl,rfl⟩

omit [NeZero k] [NeZero l] in
theorem read (w : Word l) (p : W → Ink) (orig : p ∘ z = w ∘ I.pos) :
    Sum.elim p w ∘ I.trace z = w := by
  funext j
  simp only [Function.comp_apply,trace]
  split
  next e =>
    change p (z (I.block j)) = _
    exact (congrFun orig _).trans (congrArg w e)
  next => rfl

theorem reach {P : Word k → Prop} {Q : Word l → Prop}
    (erase : ∀ w, Q w → P (w ∘ I.pos)) {v : Word l}
    (proper : Proper v) (solve : Reaches Q v) :
    Reaches P (v ∘ I.pos) := by
  intro W _ H z ring p ok eq
  have name := I.read v p eq
  have good : Vertex.Proper (I.graph H z) (Sum.elim p v) := by
    refine trace_proper ?_ (name.symm ▸ proper)
    rintro _ _ ⟨x,y,h,rfl,rfl⟩
    exact ok h
  obtain ⟨q,h,out⟩ := solve (I.divides ring).traced _ good name
  refine ⟨q ∘ Sum.inl,Vertex.restrict Sum.inl (fun _ _ e => I.map z e) good h,?_⟩
  have proj : (q ∘ Sum.inl) ∘ z = (q ∘ I.trace z) ∘ I.pos := by
    funext j
    simp only [Function.comp_apply,I.old]
  rw [proj]
  exact erase _ out

end Insertion
end
end FourColor.Augment.Local.Port.Dual
