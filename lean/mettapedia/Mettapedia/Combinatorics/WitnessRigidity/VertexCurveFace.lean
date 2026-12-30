import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveGap

/-!
# An optimal face with all fixed coordinates set to one
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped symmDiff
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}

variable {Z U V W : Finset I}

variable {l r : ℕ}

variable {X A C : Finset I}


theorem heavy_face (hn : S.card = k+l+1) (hr : R ⊆ S) :
    (cap R l).card ≤ (tailFamily S k ∩ face (S \ R) R).card := by
  refine card_le_card_of_injOn (· ∪ (S \ R)) ?_ ?_
  · intro D hd
    obtain ⟨hd,hc⟩ := mem_cap.mp hd
    have hs := union_subset (hd.trans hr) (sdiff_subset (s := S) (t := R))
    rw [← (top_extension hr hd).2,card_sdiff_of_subset hs] at hc
    refine mem_inter.mpr ⟨mem_tail.mpr (.inr ⟨hs,by dsimp; omega⟩),mem_face.mpr ?_⟩
    intro i hi
    simp only [mem_symmDiff,mem_union] at hi
    grind
  intro A ha B hb he
  exact (top_extension hr (mem_cap.mp ha).1).1.symm.trans
    ((congrArg (· ∩ R) he).trans (top_extension hr (mem_cap.mp hb).1).1)

theorem face_attains (hn : S.card = k+l+1) (hl : 2*l < S.card) (hp : 0 < l)
    (hr : R ⊆ S) (hc : R.card = 2*l) :
    (tailFamily S k).card = distance (tailFamily S k) (face (S \ R) R) +
      (2*l).choose l := by
  have hh := face_lower hn hl hp (sdiff_subset (s := S) (t := R)) hr
  have he := heavy_face hn hr
  rw [cap_size,hc] at he
  have ha := overlap_cost (tailFamily S k) (face (S \ R) R)
  rw [(face_graph sdiff_subset hr).size,hc] at ha
  have := central_even l
  omega

theorem affine_min (hn : S.card = k+l+1) (hl : 2*l < S.card) (hp : 0 < l) :
    ∃ G, Coset S G ∧ (tailFamily S k).card =
      distance (tailFamily S k) G + (2*l).choose l +
        (if S.card = 2*l+1 ∧ l % 2 = 1 then 2 else 0) ∧
      ∀ H, Coset S H → distance (tailFamily S k) G ≤ distance (tailFamily S k) H := by
  by_cases hh : S.card = 2*l+1 ∧ l % 2 = 1
  · rw [ite_eq_left hh]
    have he := (affine_exact hn hl hp (even_coset S)).mpr ⟨hh.1,hh.2,rfl⟩
    refine ⟨_,even_coset S,he,fun H hH => ?_⟩
    obtain ⟨T,ht⟩ := hH.pivots
    have := graph_lower hn hl.le ht
    omega
  simp only [ite_eq_right hh,add_zero]
  obtain ⟨R,hr,hc⟩ := exists_subset_card_eq hl.le
  have he := face_attains hn hl hp hr hc
  refine ⟨_,face_coset sdiff_subset hr,he,fun H hH => ?_⟩
  have := affine_other hn hl hp hH fun h => hh ⟨h.1,h.2.1⟩
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
