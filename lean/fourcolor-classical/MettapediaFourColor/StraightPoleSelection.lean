import MettapediaFourColor.StraightPolePacking

/-!
# Maximise first the number of separated vertices and then their weight
-/
namespace FourColor.Augment.Local.Straight.Surround.Selection
open SimpleGraph
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {W : Type} {G : SimpleGraph W} {s I : Finset W} {w : W → ℕ} {a b c x y z : W}

structure Best (G : SimpleGraph W) (s : Finset W) (w : W → ℕ) (I : Finset W) : Prop where
  subset : I ⊆ s
  free : Separate G I
  size : ∀ t ⊆ s, Separate G t → t.card ≤ I.card
  weight : ∀ t ⊆ s, Separate G t → t.card = I.card → ∑ x ∈ t, w x ≤ ∑ x ∈ I, w x

theorem select (G : SimpleGraph W) (s : Finset W) (w : W → ℕ) :
    ∃ I, Best G s w I := by
  let f := s.powerset.filter (Separate G)
  have read (t) : t ∈ f ↔ t ⊆ s ∧ Separate G t := by simp [f]
  have ne : f.Nonempty :=
    ⟨∅, (read _).mpr ⟨Finset.empty_subset _,by simp [Separate]⟩⟩
  obtain ⟨m,hm,largest⟩ := Finset.exists_max_image f Finset.card ne
  let g := f.filter fun t => t.card = m.card
  have yes : g.Nonempty := ⟨m,Finset.mem_filter.mpr ⟨hm,rfl⟩⟩
  obtain ⟨t,ht,most⟩ := Finset.exists_max_image g (fun t => ∑ x ∈ t, w x) yes
  obtain ⟨member,eq⟩ := Finset.mem_filter.mp ht
  obtain ⟨sub,sep⟩ := (read _).mp member
  refine ⟨t,sub,sep,?_,?_⟩
  · intro r hr sr
    exact (largest r ((read _).mpr ⟨hr,sr⟩)).trans_eq eq.symm
  intro r hr sr same
  exact most r (Finset.mem_filter.mpr ⟨(read _).mpr ⟨hr,sr⟩,same.trans eq⟩)

theorem add_free (free : Separate G I) (clear : ∀ b ∈ I, ¬ G.Adj a b) :
    Separate G (insert a I) := by
  intro x hx y hy
  rcases Finset.mem_insert.mp hx with rfl|u <;>
    rcases Finset.mem_insert.mp hy with rfl|v
  · simp
  · exact clear _ v
  · exact fun h => clear _ u h.symm
  exact free _ u _ v

theorem Best.covers (opt : Best G s w I) (hx : x ∈ s) (out : x ∉ I) :
    ∃ y ∈ I, G.Adj x y := by
  by_contra miss
  have free := add_free opt.free (a := x) (fun y m e => miss ⟨y,m,e⟩)
  have := opt.size _ (Finset.insert_subset hx opt.subset) free
  rw [Finset.card_insert_of_notMem out] at this
  omega

end
end FourColor.Augment.Local.Straight.Surround.Selection
