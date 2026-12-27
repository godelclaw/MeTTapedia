import MettapediaFourColor.LocalPortLabelExtension

/-!
# Lifting a whole field, including the vertices without labels

Only the marked set is given a new zero. The pinned names are the
actual differences, not independent choices from a list of readings.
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
variable {V U : Type} {G : SimpleGraph V} {H A : V → Prop}
  {l r : V → U} {p : U → Ink} {i j k : V} {a b c : U}

structure Frame (G : SimpleGraph V) (A H : V → Prop) (l r : V → U) : Prop where
  free : ∀ ⦃i j⦄, G.Adj i j → A i → ¬ A j
  away : ∀ ⦃i⦄, H i → ¬ A i
  layout : Layout (rest G A) H l r
  low : ∀ ⦃i⦄, ¬ H i → ¬ A i → ∃ t : Finset V,
    t.card ≤ 3 ∧ ∀ j, (rest G A).Adj i j → j ∈ t
  shape : Shape (rest G A) H

def Lifts (G : SimpleGraph V) (A H : V → Prop) (l r : V → U) (p : U → Ink) :=
  ∃ q, Vertex.Proper G q ∧ (∀ i, q i = 0 ↔ A i) ∧
    ∀ i, H i → q i = reading l r p i

theorem Frame.small [Fintype V] (f : Frame G A H l r) : Small (rest G A) H := by
  intro i hi
  rw [← card_neighborFinset_eq_degree]
  by_cases m : A i
  · have eq : (rest G A).neighborFinset i = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun _ h =>
        ((mem_neighborFinset _ _ _).mp h).2.1 m
    rw [eq,Finset.card_empty]
    decide
  obtain ⟨t,c,d⟩ := f.low hi m
  exact (Finset.card_le_card fun _ h => d _ ((mem_neighborFinset _ _ _).mp h)).trans c

theorem Frame.lift [Finite V] (f : Frame G A H l r) (ok : Reads H l r p) :
    Lifts G A H l r p := by
  let _ := Fintype.ofFinite V
  obtain ⟨c,m⟩ := fill f.shape f.small f.layout ok
  let q := fun i => if A i then (0 : Ink) else LowFaces.palette (c i)
  have zero (i) : q i = 0 ↔ A i := by
    unfold q
    split_ifs with h
    · exact iff_of_true rfl h
    exact iff_of_false (avoids_zero _) h
  refine ⟨q,?_,zero,fun i h => (ite_eq_right (f.away h)).trans (m i h)⟩
  intro i j e eq
  have u : ¬ A i := fun h => f.free e h ((zero j).mp (eq.symm.trans ((zero i).mpr h)))
  have v : ¬ A j := fun h => u ((zero i).mp (eq.trans ((zero j).mpr h)))
  simp only [q,ite_eq_right u,ite_eq_right v] at eq
  exact c.valid (show (rest G A).Adj i j from ⟨e,u,v⟩) (distinct _ _ eq)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Islands.Sides
