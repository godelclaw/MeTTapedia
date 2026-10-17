import Mettapedia.GraphTheory.FourColor.PortTangleKempeRestriction

/-! # Compatible component unions glue through a seam

Each side retains a complete current colouring and a saturated selection.
Equality of the two seam selections is exactly the extra condition needed
to obtain one saturated selection in the composite. Components can meet,
split under restriction, and traverse the seam more than once.
-/

namespace Mettapedia.GraphTheory.FourColor.PortTangleKempeGluing

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb PortTangleKempeHistory
open GoertzelV24HexagonPairingTargetAwareBoundary

universe u
variable {V W I K X J Z : Type u}
  (T₁ : PortTangle V I (X ⊕ J)) (T₂ : PortTangle W K (J ⊕ Z))

def joinedSelection (first : I ⊕ (X ⊕ J) → Prop)
    (second : K ⊕ (J ⊕ Z) → Prop) :
    ((I ⊕ K) ⊕ (J ⊕ J)) ⊕ (X ⊕ Z) → Prop
  | .inl (.inl (.inl i)) => first (.inl i)
  | .inl (.inl (.inr k)) => second (.inl k)
  | .inl (.inr (.inl j)) => first (.inr (.inr j))
  | .inl (.inr (.inr j)) => second (.inr (.inl j))
  | .inr (.inl x) => first (.inr (.inl x))
  | .inr (.inr z) => second (.inr (.inr z))

@[simp] theorem joined_emb₁ (first : I ⊕ (X ⊕ J) → Prop)
    (second : K ⊕ (J ⊕ Z) → Prop) (d : I ⊕ (X ⊕ J)) :
    joinedSelection first second (emb₁ d) = first d := by
  rcases d with i | (x | j) <;> rfl

@[simp] theorem joined_emb₂ (first : I ⊕ (X ⊕ J) → Prop)
    (second : K ⊕ (J ⊕ Z) → Prop) (d : K ⊕ (J ⊕ Z)) :
    joinedSelection first second (emb₂ d) = second d := by
  rcases d with k | (j | z) <;> rfl

/-- Compatible whole-component selections produce an actual whole-component
selection after serial gluing. The actual star closure and seam membership
are retained on both sides. -/
theorem region_join (c : Coloring (series T₁ T₂)) (pair : TaitColorPair)
    (first : I ⊕ (X ⊕ J) → Prop) (second : K ⊕ (J ⊕ Z) → Prop)
    (left : KempeRegion T₁ (restrict₁ T₁ T₂ c) pair first)
    (right : KempeRegion T₂ (restrict₂ T₁ T₂ c) pair second)
    (seam : ∀ j, first (.inr (.inr j)) ↔ second (.inr (.inl j))) :
    KempeRegion (series T₁ T₂) c pair (joinedSelection first second) where
  active := by
    rintro (((i | k) | (j | j)) | (x | z)) h
    · exact left.active (.inl i) h
    · exact right.active (.inl k) h
    · exact left.active (.inr (.inr j)) h
    · exact right.active (.inr (.inl j)) h
    · exact left.active (.inr (.inl x)) h
    · exact right.active (.inr (.inr z)) h
  alpha_closed := by
    rintro ((i | k) | (j | j))
    · exact left.alpha_closed i
    · exact right.alpha_closed k
    · exact (seam j).symm
    · exact seam j
  vertex_closed := by
    intro d e hd he vertex
    rcases emb_surjective d with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
      rcases emb_surjective e with ⟨b,rfl⟩ | ⟨b,rfl⟩
    · simpa only [joined_emb₁] using left.vertex_closed a b hd he
        (Sum.inl.inj (by simpa only [series,vert_emb₁] using vertex))
    · have impossible : (Sum.inl (T₁.vert a) : V ⊕ W) = .inr (T₂.vert b) := by
        simpa only [series,vert_emb₁,vert_emb₂] using vertex
      cases impossible
    · have impossible : (Sum.inr (T₂.vert a) : V ⊕ W) = .inl (T₁.vert b) := by
        simpa only [series,vert_emb₁,vert_emb₂] using vertex
      cases impossible
    · simpa only [joined_emb₂] using right.vertex_closed a b hd he
        (Sum.inr.inj (by simpa only [series,vert_emb₂] using vertex))

end Mettapedia.GraphTheory.FourColor.PortTangleKempeGluing
