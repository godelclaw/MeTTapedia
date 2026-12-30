import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphWindow

/-!
# The exact clique bound and an explicit three-bit coloring
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead PortLine TripleCNF SkipLaw
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Eight

theorem add_pair (w u v : Plane) :
    add (add w u) (add u v) = add w v := by
  funext i
  unfold add
  cases w i <;> cases u i <;> cases v i <;> rfl

theorem upper {S : Finset Plane} (h : Clique Related S) : S.card ≤ 4 := by
  by_cases hi : Set.InjOn tag ↑S
  · rw [← card_image_of_injOn hi]
    simpa using card_le_univ (S.image tag)
  unfold Set.InjOn at hi
  push Not at hi
  obtain ⟨u,hu,v,hv,he,hne⟩ := hi
  have hh : add u v = both :=
    (exception _ ((iff_good ..).mp (h u hu v hv)) (tag_zero he)).resolve_left
      (fun ha => hne (add_cancel v (ha.trans (add_self v).symm)))
  have hs : S.image (fun w => add w u) ⊆ univ.image patch := by
    intro _ ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
    have hg : Good (add (add w u) both) := by
      rw [← hh,add_pair]
      exact (iff_good ..).mp (h w hw v hv)
    exact mem_image.mpr ⟨_,mem_univ _,(window _ ((iff_good ..).mp (h w hw u hu)) hg).symm⟩
  have hk := card_le_card hs
  rw [card_image_of_injective _ (add_cancel u),card_image_of_injective _ patch_injective] at hk
  simpa using hk

theorem four : Maximum Related 4 := by
  refine ⟨⟨univ.image patch,?_,?_⟩,fun _ => upper⟩
  · intro _ hu _ hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp hu
    obtain ⟨v,_,rfl⟩ := mem_image.mp hv
    exact patch_good u v
  rw [card_image_of_injective _ patch_injective]
  simp

def color (u : Plane) := (tag u,u 0)

theorem colors : Proper Related color := by
  intro u v h he
  obtain ⟨ht,hz⟩ := Prod.mk.inj he
  rcases exception _ ((iff_good ..).mp h) (tag_zero ht) with hh|hh
  · exact add_cancel v (hh.trans (add_self v).symm)
  have he' : xor (u 0) (v 0) = true := congrFun hh 0
  simp [hz] at he'

end Eight

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
