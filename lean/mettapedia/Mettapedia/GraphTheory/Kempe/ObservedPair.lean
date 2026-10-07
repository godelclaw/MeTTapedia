import Mettapedia.GraphTheory.Kempe.ChainReadback

/-!
# Observed colours retained by a connected pair

If an active chain connects two observed vertices carrying both colours
of a transposition, every proper partial transposition still represents
both colours among the observations. Other observed colours are fixed.
The law is uniform in the graph, palette and number of observations.
-/

namespace SimpleGraph.Coloring

variable {V α : Type*} {G : SimpleGraph V} [DecidableEq α]

theorem pair_remains_observed (C D : G.Coloring α) (a b : α)
    (observed : Set V) (chain : List V) (connected : chain.IsChain G.Adj)
    (active : ∀ v ∈ chain, C v = a ∨ C v = b)
    (hpartial : ∀ v, D v = C v ∨ D v = Equiv.swap a b (C v))
    (u v : V) (hu : u ∈ observed) (hv : v ∈ observed)
    (uc : u ∈ chain) (vc : v ∈ chain) (ua : C u = a) (vb : C v = b) :
    (∃ x ∈ observed, D x = a) ∧ (∃ y ∈ observed, D y = b) := by
  have read := read_on_active_chain C D a b chain connected active
    (fun x _ => hpartial x) uc vc
  by_cases fixed : D u = C u
  · rw [ite_eq_left fixed] at read
    exact ⟨⟨u,hu,fixed.trans ua⟩,⟨v,hv,read.trans vb⟩⟩
  · rw [ite_eq_right fixed,vb] at read
    have moved := (hpartial u).resolve_left fixed
    rw [ua] at moved
    simp only [Equiv.swap_apply_left,Equiv.swap_apply_right] at read moved
    exact ⟨⟨v,hv,read⟩,⟨u,hu,moved⟩⟩

/-- A represented palette cannot acquire a spare colour when the selected
pair has an observed connected representative of each colour. -/
theorem palette_remains_observed (C D : G.Coloring α) (a b : α)
    (observed : Set V) (covers : ∀ c, ∃ v ∈ observed, C v = c)
    (chain : List V) (connected : chain.IsChain G.Adj)
    (active : ∀ v ∈ chain, C v = a ∨ C v = b)
    (hpartial : ∀ v, D v = C v ∨ D v = Equiv.swap a b (C v))
    (u v : V) (hu : u ∈ observed) (hv : v ∈ observed)
    (uc : u ∈ chain) (vc : v ∈ chain) (ua : C u = a) (vb : C v = b) :
    ∀ c, ∃ w ∈ observed, D w = c := by
  obtain ⟨left,right⟩ := pair_remains_observed C D a b observed chain connected
    active hpartial u v hu hv uc vc ua vb
  intro c
  by_cases ca : c = a
  · exact ca ▸ left
  · by_cases cb : c = b
    · exact cb ▸ right
    · obtain ⟨w,hw,value⟩ := covers c
      refine ⟨w,hw,?_⟩
      rcases hpartial w with same | swapped
      · exact same.trans value
      · simpa only [value,Equiv.swap_apply_of_ne_of_ne ca cb] using swapped

end SimpleGraph.Coloring
