import MettapediaFourColor.CoreQuotientUpperDegree

/-!
# Three neighbours identified at one core lower the degree by two

At a singleton noncore vertex, all new neighbours are images of old ones.
If three distinct old neighbours enter the core fibre, two of them can be
erased while the remaining neighbour still represents that target incidence.
The statement concerns the exact simple quotient, including every exterior
edge; it makes no claim about triangularity of a projected rotation.
-/
namespace FourColor.CoreQuotientDegreeDrop

open SimpleGraph

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V W : Type*} (G : SimpleGraph V) [G.LocallyFinite]
  (q : V → W) (core : V) (H : SimpleGraph W) [H.LocallyFinite]
  (mapped : H = G.map q)

include mapped in
theorem three_neighbours (single : CoreRemoteQuotient.SingleCore q core) {u a b c : V}
    (away : q u ≠ q core) (ea : G.Adj u a) (eb : G.Adj u b) (ec : G.Adj u c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (qa : q a = q core) (qb : q b = q core) (qc : q c = q core) :
    H.degree (q u) + 2 ≤ G.degree u := by
  let kept := ((G.neighborFinset u).erase a).erase b
  have original {v : V} (member : v ∈ kept) : G.Adj u v := by
    exact (G.mem_neighborFinset u v).mp
      (Finset.mem_erase.mp (Finset.mem_erase.mp member).2).2
  have c_kept : c ∈ kept := by
    simp only [kept, Finset.mem_erase, mem_neighborFinset]
    exact ⟨bc.symm, ac.symm, ec⟩
  let f : kept → H.neighborSet (q u) := fun v => ⟨q v.val, by
    rw [mapped]
    exact map_adj_apply' (original v.property) (fun same =>
      (original v.property).ne (CoreRemoteQuotient.singleton q core single away same))⟩
  have onto : Function.Surjective f := by
    rintro ⟨w,edge⟩
    rw [mapped] at edge
    obtain ⟨_,x,y,adjacent,hx,hy⟩ := edge
    have same : u = x := CoreRemoteQuotient.singleton q core single away hx.symm
    subst x
    by_cases ya : y = a
    · refine ⟨⟨c,c_kept⟩,Subtype.ext ?_⟩
      change q c = w
      exact qc.trans ((qa.symm.trans (congrArg q ya.symm)).trans hy)
    by_cases yb : y = b
    · refine ⟨⟨c,c_kept⟩,Subtype.ext ?_⟩
      change q c = w
      exact qc.trans ((qb.symm.trans (congrArg q yb.symm)).trans hy)
    · have member : y ∈ kept := by
        simp only [kept, Finset.mem_erase, mem_neighborFinset]
        exact ⟨yb,ya,adjacent⟩
      exact ⟨⟨y,member⟩,Subtype.ext hy⟩
  have bound : H.degree (q u) ≤ kept.card := by
    have h := Fintype.card_le_of_surjective f onto
    simpa only [Fintype.card_coe, card_neighborSet_eq_degree] using h
  have ha : a ∈ G.neighborFinset u := (G.mem_neighborFinset u a).mpr ea
  have hb : b ∈ (G.neighborFinset u).erase a :=
    Finset.mem_erase.mpr ⟨ab.symm,(G.mem_neighborFinset u b).mpr eb⟩
  have first := Finset.card_erase_add_one ha
  have second := Finset.card_erase_add_one hb
  have card : (G.neighborFinset u).card = G.degree u := rfl
  change kept.card + 1 = _ at second
  omega

end
end FourColor.CoreQuotientDegreeDrop
