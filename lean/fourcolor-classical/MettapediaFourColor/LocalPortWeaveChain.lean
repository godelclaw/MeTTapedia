import MettapediaFourColor.LocalPortWeaveRelay

/-!
# Composing implications along arbitrary sequences of overlapping regions
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Weave
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor Push
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {A : W → Ink → Prop}
  {i j k : W} {S T : Finset W} {n : ℕ}

variable {U I J : Type} {G : SimpleGraph U} {f : U → W} {R S : W → W → Prop}

def atPorts (z : I → W) (D : I → I → Prop) (x y : W) :=
  ∃ i j, D i j ∧ x = z i ∧ y = z j

theorem atPorts_iff {z : I → W} {D : I → I → Prop} {s : W → Prop} :
    Follows (atPorts z D) s ↔ Follows D (s ∘ z) := by
  constructor
  · exact fun h i j e => h ⟨i,j,e,rfl,rfl⟩
  rintro h _ _ ⟨i,j,e,rfl,rfl⟩
  exact h e

/-- Each region contributes only implications proved by paths inside it
and the inputs already established at its ports. Both the shapes and the
sets of ports may change at each step. Two subproofs may overlap. -/
inductive Derived (H : SimpleGraph W) (p q : W → Ink) : (W → W → Prop) → Prop where
  | start {I : Type} {z : I → W} : Derived H p q (atPorts z (fun _ _ => False))
  | join {R S : W → W → Prop} : Derived H p q R → Derived H p q S →
      Derived H p q (fun i j => R i j ∨ S i j)
  | restrict {R S : W → W → Prop} : Derived H p q R → (∀ i j, S i j → R i j) →
      Derived H p q S
  | region {I J U : Type} {G : SimpleGraph U} {f : U → W}
      {x : I → U} {y : J → U} {D : I → I → Prop} {E : J → J → Prop} :
      Fold G H f → Derived H p q (atPorts (f ∘ y) E) →
      (∀ i j, D i j → Flow G (p ∘ f) (q ∘ f) (atPorts y E) (x i) (x j)) →
      Derived H p q (atPorts (f ∘ x) D)

theorem Derived.holds (w : Derived H p q R) (a : Vertex.Proper H p)
    (b : Vertex.Proper H q) {s : W → Prop} (d : Vertex.Proper H (paint p q s)) :
    Follows R s := by
  induction w with
  | start => exact atPorts_iff.mpr (fun _ _ h => h.elim)
  | join _ _ r t =>
    rintro i j (e|e)
    · exact r e
    · exact t e
  | restrict _ sub prev => exact fun i j e => prev (sub i j e)
  | @region I J U G f x y D E h _ step prev =>
    refine (atPorts_iff (z := f ∘ x) (D := D) (s := s)).mpr ?_
    intro i j e
    have local_ok : Vertex.Proper G (paint (p ∘ f) (q ∘ f) (s ∘ f)) := h.proper d
    have far : Follows (atPorts y E) (s ∘ f) :=
      atPorts_iff.mpr ((atPorts_iff (z := f ∘ y) (s := s)).mp prev)
    exact carries (s := s ∘ f) (h.proper a) (h.proper b) local_ok far (step i j e)

/-- A collection of local paths eliminates every mixture as soon
as one head region carries a demand to a veto. The head and the
regions proving D need not exhaust the graph. -/
theorem Derived.refuse {x : I → U} {D : I → I → Prop}
    (w : Derived H p q (atPorts (f ∘ x) D)) (a : Vertex.Proper H p)
    (b : Vertex.Proper H q) (h : Fold G H f) {u v : U}
    (start : ¬A (f u) (p (f u))) (stop : ¬A (f v) (q (f v)))
    (path : Flow G (p ∘ f) (q ∘ f) (atPorts x D) u v) :
    ¬ Within H p q A 0 := by
  rintro ⟨r,d,allow,B,size,pay⟩
  let s := fun i => r i = q i
  have eq : paint p q s = r := by
    funext j
    unfold paint
    split
    · next e => exact Eq.symm e
    · next e =>
      by_contra n
      have m := pay j ⟨Ne.symm n,e⟩
      exact (Nat.not_lt_of_ge size) (Finset.card_pos.mpr ⟨_,m⟩)
  have clear : Vertex.Proper H (paint p q s) := eq.symm ▸ d
  have seen : Follows (atPorts x D) (s ∘ f) :=
    atPorts_iff.mpr ((atPorts_iff (z := f ∘ x) (s := s)).mp (w.holds a b clear))
  have ok : ∀ i, (A ∘ f) i (paint (p ∘ f) (q ∘ f) (s ∘ f) i) := by
    intro i
    change A (f i) (paint p q s (f i))
    rw [eq]
    exact allow _
  exact stop ((admits_iff (A := A ∘ f) (R := atPorts x D) (h.proper a)
    (h.proper b)).mp ⟨s ∘ f,h.proper clear,seen,ok⟩ _ _ start path)

/-- Composed implications have the same meaning as paths in the full
graph. In the converse direction one region suffices. -/
theorem derived_iff (a : Vertex.Proper H p) (b : Vertex.Proper H q) :
    Derived H p q R ↔ ∀ i j, R i j → From H p q i j := by
  constructor
  · intro h i j e
    have d : Vertex.Proper H (paint p q (From H p q i)) :=
      (paint_iff a b _).mpr (fun _ _ g path => path.tail g)
    exact h.holds a b d e .refl
  intro t
  have relay : Derived H p q (atPorts (id ∘ id) R) := by
    refine .region (G := H) (f := id) (x := id) (y := id)
      (E := fun _ _ => False) (fun _ _ e => e) .start ?_
    intro i j e
    have step : ∀ i j, From H p q i j →
        Flow H p q (atPorts id (fun _ _ => False)) i j := by
      intro u v path
      induction path with
      | refl => exact .refl
      | tail _ g ih => exact ih.tail (.inl g)
    exact step i j (t i j e)
  exact relay.restrict (fun i j e => ⟨i,j,e,rfl,rfl⟩)

end
end FourColor.Augment.Local.Port.Dual.Moment.Weave
