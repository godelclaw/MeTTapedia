import Mettapedia.Combinatorics.WitnessRigidity.IsolationEdgeSet

/-!
# Each bipartite edge contributes one name and two directed arcs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead LabelCover SkipTrace SkipLaw
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}

theorem edge_card (hs : ∀ i j, G i j → G j i) (ha : Across G side) :
    (arcs G).card = 2 * (basis (forbidden G)).card := by
  rw [forbidden_basis ha,← Fintype.card_bool,← Fintype.card_coe,← Fintype.card_coe,
    ← Fintype.card_prod]
  let f : ↥(arcs G) → Bool × ↥(forbidden G) :=
    fun e => (side e.val.1,⟨endpoints e.val,mem_image_of_mem _ e.property⟩)
  apply Fintype.card_congr (Equiv.ofBijective f _)
  have he (e : ↥(arcs G)) : G e.val.1 e.val.2 := (mem_filter.mp e.property).2
  constructor
  · intro e u h
    have hj : endpoints e.val = endpoints u.val := congrArg (fun p => p.2.val) h
    have h₁ := (endpoints_true e.val e.val.1).mpr (Or.inl rfl)
    have h₂ := (endpoints_true e.val e.val.2).mpr (Or.inr rfl)
    exact Subtype.ext (edge_unique ha (he e) (he e) (he u) (congrArg Prod.fst h)
      h₁ h₂ (hj ▸ h₁) (hj ▸ h₂))
  rintro ⟨b,⟨x,hx⟩⟩
  obtain ⟨⟨i,j⟩,hh,rfl⟩ := mem_image.mp hx
  by_cases hb : side i = b
  · exact ⟨⟨(i,j),hh⟩,Prod.ext hb rfl⟩
  have hi : G i j := (mem_filter.mp hh).2
  have hj : side j = b := by
    have := ha i j hi
    cases b <;> cases a : side i <;> cases c : side j <;> simp_all
  refine ⟨⟨(j,i),by simp [hs i j hi]⟩,Prod.ext hj (Subtype.ext ?_)⟩
  change endpoints (j,i) = endpoints (i,j)
  funext k
  simp [endpoints,or_comm]

theorem edge_rows (hs : ∀ i j, G i j → G j i) (ha : Across G side) (i : I) :
    (rows (forbidden G) i).card ≤ (nb G i).card := by
  obtain ⟨T,ht,hg⟩ := table hs ha id (fun _ _ _ _ _ _ h => h)
  have h : Represents T (fun x => ¬ generates (forbidden G) x) :=
    fun x => (forbidden_iff G x).trans (hg x)
  exact (rows_min h i).trans (ht i)

theorem edge_represents (G : I → I → Prop) : Represents (rows (forbidden G)) (Legal G) :=
  fun x => (forbidden_iff G x).symm.trans (rows_represent (forbidden_proper G) x)

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
