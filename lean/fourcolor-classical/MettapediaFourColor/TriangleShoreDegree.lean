import MettapediaFourColor.CoreCliqueShore

/-! Exact degree accounting on the shared triangle of two induced shores. -/
namespace FourColor.TriangleShoreDegree

open SimpleGraph CliqueSeparatorColouring

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  Mettapedia.GraphTheory.FourColor.GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  Mettapedia.GraphTheory.FourColor.GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem induced_degree (s : Finset V) (v : V) (inside : v ∈ s) :
    (G.induce (s : Set V)).degree (⟨v,inside⟩ : ↥(s : Set V)) =
      (G.neighborFinset v ∩ s).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun w _ => w.val)
  · intro w member
    exact Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset v w.val).mpr
        ((G.induce (s : Set V)).mem_neighborFinset _ _ |>.mp member),w.property⟩
  · intro u _ w _ same
    exact Subtype.ext same
  · intro w member
    obtain ⟨near,kept⟩ := Finset.mem_inter.mp member
    exact ⟨⟨w,kept⟩,
      (G.induce (s : Set V)).mem_neighborFinset _ _ |>.mpr
        ((G.mem_neighborFinset v w).mp near),rfl⟩

theorem seam_degree {left right : Finset V} (split : Split G Finset.univ left right)
    (triangle : (left ∩ right).card = 3) (v : V) (member : v ∈ left ∩ right) :
    (G.induce (left : Set V)).degree (⟨v,(Finset.mem_inter.mp member).1⟩ : ↥(left : Set V)) +
      (G.induce (right : Set V)).degree (⟨v,(Finset.mem_inter.mp member).2⟩ : ↥(right : Set V)) =
      G.degree v + 2 := by
  let N := G.neighborFinset v
  have union : (N ∩ left) ∪ (N ∩ right) = N := by
    rw [← Finset.inter_union_distrib_left,split.cover,Finset.inter_univ]
  have inter : (N ∩ left) ∩ (N ∩ right) = N ∩ (left ∩ right) := by
    ext w
    simp only [Finset.mem_inter]
    tauto
  have seam : N ∩ (left ∩ right) = (left ∩ right).erase v := by
    ext w
    simp only [Finset.mem_inter,Finset.mem_erase]
    constructor
    · rintro ⟨near,hl,hr⟩
      exact ⟨((G.mem_neighborFinset v w).mp near).ne.symm,hl,hr⟩
    · rintro ⟨different,hl,hr⟩
      exact ⟨(G.mem_neighborFinset v w).mpr
        (split.clique member (Finset.mem_inter.mpr ⟨hl,hr⟩) different.symm),hl,hr⟩
  have count := Finset.card_union_add_card_inter (N ∩ left) (N ∩ right)
  rw [union,inter,seam,Finset.card_erase_of_mem member,triangle] at count
  rw [induced_degree,induced_degree]
  simpa only [N,SimpleGraph.card_neighborFinset_eq_degree] using count.symm

end
end FourColor.TriangleShoreDegree
