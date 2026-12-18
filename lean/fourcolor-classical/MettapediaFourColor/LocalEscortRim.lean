import MettapediaFourColor.LocalEscortPath

/-! # Edge sets touched by a path -/
namespace FourColor.Augment.Local.Escort
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G M N A B D H : SimpleGraph V} {p q : V → F2} {x y : V}

variable [Fintype V] {c : H.ConnectedComponent}

def rim (c : H.ConnectedComponent) (D : SimpleGraph V) :=
  Finset.univ.biUnion (fun i : c => D.incidenceFinset i.val)

theorem rim_mem : s(x,y) ∈ rim c D ↔ D.Adj x y ∧ (x ∈ c.supp ∨ y ∈ c.supp) := by
  constructor
  · intro h
    obtain ⟨i,_,e⟩ := Finset.mem_biUnion.mp h
    obtain ⟨d,k⟩ := (D.mem_incidenceFinset (v := _) (e := _)).mp e
    refine ⟨d,?_⟩
    rw [Sym2.mem_iff] at k
    rcases k with h|h
    · exact .inl (h ▸ i.property)
    exact .inr (h ▸ i.property)
  · rintro ⟨e,h|h⟩
    · exact Finset.mem_biUnion.mpr ⟨⟨x,h⟩,Finset.mem_univ _,
        (D.mem_incidenceFinset (v := _) (e := _)).mpr
        ⟨e,Sym2.mem_mk_left _ _⟩⟩
    exact Finset.mem_biUnion.mpr ⟨⟨y,h⟩,Finset.mem_univ _,
      (D.mem_incidenceFinset (v := _) (e := _)).mpr
        ⟨e,Sym2.mem_mk_right _ _⟩⟩

theorem rim_le (c : H.ConnectedComponent) (D : SimpleGraph V) :
    (rim c D).card ≤ ends c D := by
  refine Finset.card_biUnion_le.trans ?_
  exact le_of_eq (Finset.sum_congr rfl fun i _ =>
    (D.card_incidenceFinset_eq_degree i.val).trans (degree_instance_independent _ _ _))

theorem rim_eq (c : H.ConnectedComponent) (D : SimpleGraph V)
    (cut : ∀ i j, D.Adj i j → i ∈ c.supp → j ∉ c.supp) :
    (rim c D).card = ends c D := by
  unfold rim
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ =>
      (D.card_incidenceFinset_eq_degree i.val).trans (degree_instance_independent _ _ _)
  intro i _ j _ ne
  refine Finset.disjoint_left.mpr ?_
  rintro ⟨a,b⟩ k l
  obtain ⟨e,t⟩ := (D.mem_incidenceFinset (v := _) (e := _)).mp k
  have t' := ((D.mem_incidenceFinset (v := _) (e := _)).mp l).2
  rw [Sym2.mem_iff] at t t'
  have d : D.Adj a b := e
  rcases t with t|t <;> rcases t' with t'|t'
  · exact ne (Subtype.ext (t.trans t'.symm))
  · exact cut _ _ d (t ▸ i.property) (t' ▸ j.property)
  · exact cut _ _ d.symm (t ▸ i.property) (t' ▸ j.property)
  exact ne (Subtype.ext (t.trans t'.symm))

end
end FourColor.Augment.Local.Escort
