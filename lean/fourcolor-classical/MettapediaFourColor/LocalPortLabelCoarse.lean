import MettapediaFourColor.LocalPortLabelSupply

/-!
# The intrinsic smaller graph

The vertices are marks. Two marks are adjacent when they label
a common pin. The projection forgets neither end of any side.
Thus the reconstructed value at each pin is determined by the
smaller colouring even though the extension elsewhere can vary.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands.Sides
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
variable {V : Type} {G : SimpleGraph V} {H A : V → Prop}
  {l r : V → V} {p : V → Ink} {i j k a b c : V}

def coarse (G : SimpleGraph V) (A : V → Prop) : SimpleGraph (Subtype A) where
  Adj a b := a ≠ b ∧ ∃ i, label G A i a.val ∧ label G A i b.val
  symm := by
    constructor
    rintro a b ⟨ne,i,x,y⟩
    exact ⟨ne.symm,i,y,x⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem shrink [Finite V] (h : pins G A i) : Nat.card (Subtype A) < Nat.card V := by
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective (@Subtype.val V A) Subtype.val_injective
  intro onto
  obtain ⟨x,hx⟩ := onto i
  exact h.off ((congrArg A hx).mp x.property)

def pull (A : V → Prop) (q : Subtype A → Ink) (i : V) :=
  if h : A i then q ⟨i,h⟩ else 0

theorem Labels.reads (u : Labels G A l r) {q : Subtype A → Ink}
    (ok : Vertex.Proper (coarse G A) q) : Reads (pins G A) l r (pull A q) := by
  intro i hi
  obtain ⟨d,w⟩ := u.sides i hi
  have x := (w (l i)).mpr (.inl rfl)
  have y := (w (r i)).mpr (.inr rfl)
  unfold pull
  rw [dite_eq_left x.link.1,dite_eq_left y.link.1]
  exact ok (show (coarse G A).Adj ⟨l i,x.link.1⟩ ⟨r i,y.link.1⟩ from
    ⟨fun e => d (congrArg Subtype.val e),i,x,y⟩)

theorem restore [Finite V] (s : Rim G A ∨ Fork G A) {q : Subtype A → Ink}
    (ok : Vertex.Proper (coarse G A) q) :
    ∃ c, Vertex.Proper G c ∧ (∀ i, c i = 0 ↔ A i) ∧
      ∀ ⦃i a b⦄, label G A i a → label G A i b → a ≠ b → c i = pull A q a + pull A q b := by
  obtain ⟨l,r,u,_,go⟩ := reconstruction s
  obtain ⟨c,h,m,k⟩ := go _ (u.reads ok)
  exact ⟨c,h,m,fun _ _ _ a b ne => (k _ a.pin).trans ((u.side a b ne).value _)⟩

def paintable (G : SimpleGraph V) := ∃ c, Vertex.Proper G c

theorem descend [Finite V] (s : Rim G A ∨ Fork G A) (ok : paintable (coarse G A)) :
    paintable G := by
  obtain ⟨_,u⟩ := ok
  obtain ⟨c,k,_⟩ := restore s u
  exact ⟨c,k⟩

theorem contract [Finite V] [G.LocallyFinite] {R : SimpleGraphDartRotation.Data G}
    (geo : WheelGeometricDomain.Data R) (con : G.Connected) (sm : Region.Supply G)
    (s : Rim G A ∨ Fork G A) (h : pins G A i) : paintable G := by
  obtain ⟨l,r,_,u,go⟩ := reconstruction s
  obtain ⟨p,v⟩ := u.reduce geo con h sm
  obtain ⟨c,k,_⟩ := go p v
  exact ⟨c,k⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands.Sides
