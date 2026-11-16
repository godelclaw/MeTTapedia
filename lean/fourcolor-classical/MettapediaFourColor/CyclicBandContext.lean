import MettapediaFourColor.CyclicBandFold

/-!
# Cyclic-band reconstruction in an arbitrary shared exterior

All outside vertices and edges, including attachments at either boundary,
remain in one graph. A complete shorter colouring pulls back through the
fold. A full column period fixes both interfaces pointwise, so no exterior
colour or attachment is reselected. Spherical replacement is not asserted
by this graph-level statement.
-/
namespace FourColor.CyclicBandContext
open SimpleGraph
variable {I X : Type*} (c : Equiv.Perm I) (H : SimpleGraph X)
  (left right : X → I → Prop)

abbrev Vertex (k : ℕ) (I X : Type*) := X ⊕ CyclicBandFold.Vertex k I

def rel (k : ℕ) : Vertex k I X → Vertex k I X → Prop
  | .inl x,.inl y => H.Adj x y
  | .inl x,.inr (r,i) => (r=0 ∧ left x i) ∨ (r=Fin.last (k+1) ∧ right x i)
  | .inr v,.inr w => CyclicBandFold.rel c k v w
  | _,_ => False

def graph (k : ℕ) := SimpleGraph.fromRel (rel c H left right k)

def map (k p : ℕ) : Vertex (k+2*p) I X → Vertex k I X
  | .inl x => .inl x
  | .inr v => .inr (CyclicBandFold.map c k p v)

theorem rel_distinct (noFixed : ∀ i, c i ≠ i) {k : ℕ} {v w : Vertex k I X}
    (edge : rel c H left right k v w) : v ≠ w := by
  rcases v with x | v <;> rcases w with y | w
  · exact fun same => H.ne_of_adj edge (Sum.inl.inj same)
  · intro same
    cases same
  · exact edge.elim
  · exact fun same => CyclicBandFold.rel_distinct c noFixed edge (Sum.inr.inj same)

theorem mapped_rel (k p : ℕ) (period : ∀ i, (c^[p]) i = i)
    {v w : Vertex (k+2*p) I X} (edge : rel c H left right (k+2*p) v w) :
    rel c H left right k (map c k p v) (map c k p w) ∨
      rel c H left right k (map c k p w) (map c k p v) := by
  rcases v with x | v <;> rcases w with y | w
  · exact Or.inl edge
  · rcases w with ⟨r,i⟩
    change (r=0 ∧ left x i) ∨ (r=Fin.last (k+2*p+1) ∧ right x i) at edge
    rcases edge with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · left
      change rel c H left right k (.inl x) (.inr (CyclicBandFold.map c k p (0,i)))
      rw [CyclicBandFold.first_fixed]
      exact Or.inl ⟨rfl,h⟩
    · left
      change rel c H left right k (.inl x)
        (.inr (CyclicBandFold.map c k p (Fin.last (k+2*p+1),i)))
      rw [CyclicBandFold.last_fixed c k p period]
      exact Or.inr ⟨rfl,h⟩
  · exact edge.elim
  · exact CyclicBandFold.mapped_rel c k p edge

def hom (noFixed : ∀ i, c i ≠ i) (k p : ℕ) (period : ∀ i, (c^[p]) i = i) :
    graph c H left right (k+2*p) →g graph c H left right k where
  toFun := map c k p
  map_rel' := by
    intro v w edge
    rcases edge with ⟨_,h | h⟩
    · rcases mapped_rel c H left right k p period h with a | a
      · exact ⟨rel_distinct c H left right noFixed a,Or.inl a⟩
      · exact ⟨(rel_distinct c H left right noFixed a).symm,Or.inr a⟩
    · rcases mapped_rel c H left right k p period h with a | a
      · exact ⟨(rel_distinct c H left right noFixed a).symm,Or.inr a⟩
      · exact ⟨rel_distinct c H left right noFixed a,Or.inl a⟩

def colouring {α : Type*} (noFixed : ∀ i, c i ≠ i) (k p : ℕ)
    (period : ∀ i, (c^[p]) i = i) (C : (graph c H left right k).Coloring α) :
    (graph c H left right (k+2*p)).Coloring α :=
  .mk (fun v => C (map c k p v))
    (fun e => C.valid ((hom c H left right noFixed k p period).map_adj e))

theorem exterior {α : Type*} (noFixed : ∀ i, c i ≠ i) (k p : ℕ)
    (period : ∀ i, (c^[p]) i = i) (C : (graph c H left right k).Coloring α) (x : X) :
    colouring c H left right noFixed k p period C (.inl x) = C (.inl x) := rfl

end FourColor.CyclicBandContext
