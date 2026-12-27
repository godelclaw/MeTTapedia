import MettapediaFourColor.LocalPortLabelCorner

/-!
# Unordered data suffice at each shared vertex

Across a blank triangle the necessary third side is already present.
Only contacts not lying in such triangles need a separate check.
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

def Link (G : SimpleGraph V) (A : V → Prop) (i j : V) :=
  ∃ a b c k, label G A i a ∧ label G A i b ∧ label G A j a ∧ label G A j c ∧
    label G A k b ∧ label G A k c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem Corners.linked (s : Corners G A) (u : blank G A i j k) : Link G A i j := by
  obtain ⟨a,b,c,x,y,z,ne⟩ := s.caps u
  exact ⟨a,b,c,k,⟨j,k,u,x⟩,⟨k,j,u.turn,y⟩,⟨i,k,u.swap,x.flip⟩,⟨k,i,u.swap.turn,z⟩,
    ⟨i,j,u.turn.swap,y.flip⟩,⟨j,i,u.swap.turn.swap,z.flip⟩,ne⟩

structure Front (G : SimpleGraph V) (A : V → Prop) : Prop extends Corners G A where
  seam : ∀ ⦃i j⦄, pins G A i → pins G A j → G.Adj i j → (∀ k, ¬ blank G A i j k) →
    Link G A i j

structure Labels (G : SimpleGraph V) (A : V → Prop) (l r : V → V) : Prop where
  sides : ∀ i, pins G A i → l i ≠ r i ∧ ∀ x, label G A i x ↔ x = l i ∨ x = r i

theorem Corners.labels (s : Corners G A) : ∃ l r, Labels G A l r := by
  have q (i) : ∃ a b, pins G A i → a ≠ b ∧ ∀ x, label G A i x ↔ x = a ∨ x = b := by
    by_cases h : pins G A i
    · obtain ⟨a,b,k⟩ := s.pair h
      exact ⟨a,b,fun _ => k⟩
    exact ⟨i,i,fun t => (h t).elim⟩
  choose l r lr using q
  exact ⟨l,r,⟨lr⟩⟩

theorem Labels.span (s : Labels G A l r) : Spans G (pins G A) l r := by
  have left (i) (m : pins G A i) := ((s.sides i m).2 (l i)).mpr (.inl rfl)
  have right (i) (m : pins G A i) := ((s.sides i m).2 (r i)).mpr (.inr rfl)
  exact ⟨fun i m k => k.off (left i m).link.1,fun i m k => k.off (right i m).link.1,
    fun i m => (left i m).link.2.symm,fun i m => (right i m).link.2,fun i m => (s.sides i m).1⟩

theorem label.pin (u : label G A i a) : pins G A i := by
  obtain ⟨j,k,h,_⟩ := u
  exact ⟨j,k,h⟩

theorem Labels.side (s : Labels G A l r) (u : label G A i a) (v : label G A i b)
    (ne : a ≠ b) : Side l r i a b := by
  have h := (s.sides i u.pin).2
  rcases (h _).mp u with x|x <;> rcases (h _).mp v with y|y
  · exact (ne (x.trans y.symm)).elim
  · exact .inl ⟨x.symm,y.symm⟩
  · exact .inr ⟨y.symm,x.symm⟩
  exact (ne (x.trans y.symm)).elim

theorem Labels.touch (s : Labels G A l r) (u : Link G A i j) :
    Touch (pins G A) l r i j := by
  obtain ⟨a,b,c,k,x,y,z,w,v,t,ab,ac,bc⟩ := u
  exact ⟨a,b,c,k,s.side x y ab,s.side z w ac,v.pin,s.side v t bc⟩

theorem Front.edge (s : Front G A) (u : Labels G A l r)
    (x : pins G A i) (y : pins G A j) (e : G.Adj i j) :
    Touch (pins G A) l r i j := by
  apply u.touch
  by_cases h : ∃ k, blank G A i j k
  · exact s.linked h.choose_spec
  exact s.seam x y e (fun k a => h ⟨k,a⟩)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands.Sides
