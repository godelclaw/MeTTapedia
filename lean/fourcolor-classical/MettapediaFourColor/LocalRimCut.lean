import MettapediaFourColor.LocalNeighbours

/-!
# Counting the boundary by rings and wires

Orient every horizontal cycle forward. Each occupied proper part
of a ring has at least one forward exit. Over the whole shore, the
number of backward exits is the same. Wire exits are counted separately.
-/
namespace FourColor.Augment.Local.Barrel
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {k : ℕ} {S : Finset (V k)} {x : V k}

def exits (S : Finset (V k)) (f : V k → V k) := S.filter fun x => f x ∉ S

theorem exit {f : V k → V k} : x ∈ exits S f ↔ x ∈ S ∧ f x ∉ S := Finset.mem_filter

theorem card_balance (S : Finset (V k)) : (exits S forth).card = (exits S back).card := by
  have eq : (S.filter fun x => forth x ∈ S).card = (S.filter fun x => back x ∈ S).card := by
    refine Finset.card_bij (fun i _ => forth i) ?_ ?_ ?_
    · intro i h
      obtain ⟨a,b⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨b,by simpa using a⟩
    · intro i _ j _ h
      simpa using congrArg back h
    intro i h
    obtain ⟨a,b⟩ := Finset.mem_filter.mp h
    exact ⟨back i,Finset.mem_filter.mpr ⟨b,by simpa using a⟩,forth_back _⟩
  have a := Finset.card_filter_add_card_filter_not (s := S) (fun x => forth x ∈ S)
  have b := Finset.card_filter_add_card_filter_not (s := S) (fun x => back x ∈ S)
  unfold exits
  omega

def Boundary (S : Finset (V k)) (C : Finset (Sym2 (V k))) :=
  ∀ ⦃x y⦄, x ∈ S → y ∉ S → (graph k).Adj x y → s(x,y) ∈ C

def fees (S : Finset (V k)) (f : V k → V k) :=
  (exits S f).image fun x => s(x,f x)

theorem fees_card (S : Finset (V k)) (f : V k → V k) :
    (fees S f).card = (exits S f).card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj eq
  rcases Sym2.eq_iff.mp eq with ⟨a,_⟩|⟨a,_⟩
  · exact a
  exact ((exit.mp hj).2 (a ▸ (exit.mp hi).1)).elim

theorem fees_sep (S : Finset (V k)) {f g : V k → V k} (h : ∀ i, f i ≠ g i) :
    Disjoint (fees S f) (fees S g) := by
  apply Finset.disjoint_left.mpr
  intro _ a b
  obtain ⟨i,u,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨j,v,eq⟩ := Finset.mem_image.mp b
  rcases Sym2.eq_iff.mp eq with ⟨rfl,d⟩|⟨d,_⟩
  · exact h _ d.symm
  exact (exit.mp u).2 (d ▸ (exit.mp v).1)

variable {C : Finset (Sym2 (V k))}

theorem Boundary.cost (h : Boundary S C) :
    2 * (exits S forth).card + (exits S mate).card ≤ C.card := by
  have sub (f : V k → V k) (p : ∀ x, (graph k).Adj x (f x)) : fees S f ⊆ C := by
    intro _ a
    obtain ⟨x,b,rfl⟩ := Finset.mem_image.mp a
    exact h (exit.mp b).1 (exit.mp b).2 (p x)
  have d := Finset.card_le_card (Finset.union_subset
    (Finset.union_subset (sub forth forth_adj) (sub back back_adj)) (sub mate mate_adj))
  have a : ∀ x : V k, forth x ≠ mate x := fun i z => mate_diff i (by rw [← z,ht_forth])
  have b : ∀ x : V k, back x ≠ mate x := fun i z => mate_diff i (by rw [← z,ht_back])
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨fees_sep S a,fees_sep S b⟩),
    Finset.card_union_of_disjoint (fees_sep S separate),
    fees_card,fees_card,fees_card,← card_balance] at d
  omega

def Partial (S : Finset (V k)) := ∀ x ∈ S, ∃ y ∉ S, ht x = ht y

theorem Partial.leave (p : Partial S) (a : x ∈ S) :
    ∃ z ∈ exits S forth, ht z = ht x := by
  obtain ⟨y,b,eq⟩ := p _ a
  by_contra! h
  have step (i) (d : i ∈ S) (e : ht i = ht x) : forth i ∈ S :=
    Classical.byContradiction fun n => h i (exit.mpr ⟨d,n⟩) e
  let T := S.filter fun i => ht i = ht x
  obtain ⟨z,l,m⟩ := T.exists_max_image pos ⟨x,Finset.mem_filter.mpr ⟨a,rfl⟩⟩
  obtain ⟨c,d⟩ := Finset.mem_filter.mp l
  have f := step z c d
  have w := m (forth z) (Finset.mem_filter.mpr ⟨f,(ht_forth z).trans d⟩)
  have t := (forward z).2
  have zero : pos (forth z) = 0 := by unfold follows at t; omega
  have all (i : ℕ) (u : i < len k (ht x)) : site k (ht x) i ∈ S := by
    induction i with
    | zero =>
      have q := lookup (forth z)
      rw [zero,ht_forth,d] at q
      rwa [q]
    | succ i ih =>
      have q := at_site (range x) (j := i) (by omega)
      have r := at_site (range x) u
      rw [← forth_eq (q.1.trans r.1.symm) (.inl (by rw [q.2,r.2]))]
      exact step _ (ih (by omega)) q.1
  apply b
  rw [← lookup y,← eq]
  exact all _ (by rw [eq]; exact slot y)

theorem Partial.rows (p : Partial S) : (S.image ht).card ≤ (exits S forth).card := by
  have sub : S.image ht ⊆ (exits S forth).image ht := by
    intro i t
    obtain ⟨x,a,rfl⟩ := Finset.mem_image.mp t
    exact Finset.mem_image.mpr (p.leave a)
  exact (Finset.card_le_card sub).trans Finset.card_image_le

end
end FourColor.Augment.Local.Barrel
