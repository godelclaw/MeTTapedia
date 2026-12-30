import MettapediaFourColor.HexTurnExit

/-!
# Matching the cells using actual ports
-/
namespace FourColor.HexTurn.Net
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {J : Type} [Finite J] (w : Wiring J)

/-- Petersen's count with parallel edges allowed. Tutte's theorem is
applied to the simple graph, but we count all three ports separately. -/
theorem perfect : ∃ M : (graph w).Subgraph, M.IsPerfectMatching := by
  classical
  let : Fintype J := Fintype.ofFinite _
  rw [SimpleGraph.tutte]
  intro u
  let H := (⊤ : (graph w).Subgraph).deleteVerts u
  let R := H.coe
  let F : H.verts → J := fun v => v.val
  let C := ↥R.oddComponents
  let : Fintype C := Fintype.ofFinite C
  let block (c : C) := c.val.supp.toFinset.image F
  let openings (c : C) := exits w (block c)
  have size (c : C) : 3 ≤ (openings c).card := by
    apply three
    have e : (block c).card = c.val.supp.ncard :=
      (card_image_of_injective _ Subtype.val_injective).trans
        (Set.ncard_eq_toFinset_card' _).symm
    rw [e]
    exact c.property
  have separate : (↑(univ : Finset C) : Set C).PairwiseDisjoint openings := by
    intro c _ d _ cd
    apply Finset.disjoint_left.mpr
    intro e ec ed
    obtain ⟨i,hi,fi⟩ := mem_image.mp ((mem_exits _ _ _).mp ec).1
    obtain ⟨j,hj,fj⟩ := mem_image.mp ((mem_exits _ _ _).mp ed).1
    have : i = j := Subtype.ext (fi.trans fj.symm)
    subst j
    exact cd (Subtype.ext (ConnectedComponent.eq_of_common_vertex
      (Set.mem_toFinset.mp hi) (Set.mem_toFinset.mp hj)))
  let E := univ.biUnion openings
  have small : Fintype.card C * 3 ≤ E.card := by
    rw [show E.card = _ from card_biUnion separate]
    simpa using sum_le_sum (s := (univ : Finset C)) (fun c _ => size c)
  have hit : E.image w.mate ⊆ u.toFinset ×ˢ univ := by
    intro e he
    obtain ⟨k,hk,rfl⟩ := mem_image.mp he
    obtain ⟨c,_,b⟩ := mem_biUnion.mp hk
    obtain ⟨x,n⟩ := (mem_exits w _ _).mp b
    obtain ⟨i,hi,fi⟩ := mem_image.mp x
    refine mem_product.mpr ⟨Set.mem_toFinset.mpr ?_,mem_univ _⟩
    by_contra no
    let j : H.verts := ⟨(w.mate k).1,Set.mem_univ _,no⟩
    have ij : R.Adj i j := by
      apply Subgraph.deleteVerts_adj.mpr
      refine ⟨i.property.1,i.property.2,j.property.1,j.property.2,?_⟩
      change (graph w).Adj (F i) (w.mate k).1
      rw [fi]
      exact ⟨k.2,rfl⟩
    apply n
    exact mem_image.mpr ⟨j,Set.mem_toFinset.mpr
      ((c.val.mem_supp_congr_adj ij).mp (Set.mem_toFinset.mp hi)),rfl⟩
  have bound := card_le_card hit
  rw [card_image_of_injective _ w.twice.injective,card_product,card_univ,
    Fintype.card_fin,← Set.ncard_eq_toFinset_card'] at bound
  change ¬ u.ncard < R.oddComponents.ncard
  rw [← Nat.card_coe_set_eq]
  change ¬ u.ncard < Nat.card C
  rw [Nat.card_eq_fintype_card]
  omega

/-- Resolve parallel choices once per matched pair. -/
theorem select : ∃ k : J → Fin 3, ∀ i, ∃ j, w.mate (i,k i) = (j,k j) := by
  classical
  let : Fintype J := Fintype.ofFinite _
  let : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J)
    (Fintype.equivFin J).injective
  obtain ⟨M,matched,whole⟩ := perfect w
  choose p hp hu using fun i => matched (whole i)
  have inv (i : J) : p (p i) = i := hu (p i) _ (hp i).symm |>.symm
  have diff (i) : p i ≠ i := (hp i).ne.symm
  choose f hf using show ∀ i, ∃ r, (w.mate (i,r)).1 = p i from
    fun i => M.adj_sub (hp i)
  let k := fun i => if i < p i then f i else (w.mate (p i,f (p i))).2
  refine ⟨k,fun i => ⟨p i,?_⟩⟩
  rcases (diff i).lt_or_gt with t|t
  · have eq : (p (p i), (w.mate (p i,f (p i))).2) = w.mate (p i,f (p i)) :=
      Prod.ext (hf _).symm rfl
    simp only [k,inv,ite_eq_left t,ite_eq_right t.not_gt] at eq ⊢
    rw [eq,w.twice]
  have eq : (p i, (w.mate (i,f i)).2) = w.mate (i,f i) :=
    Prod.ext (hf _).symm rfl
  simpa only [k,inv,ite_eq_left t,ite_eq_right t.not_gt] using eq.symm

end
end FourColor.HexTurn.Net
