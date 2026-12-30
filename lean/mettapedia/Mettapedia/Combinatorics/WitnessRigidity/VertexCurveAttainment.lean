import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveUnique

/-!
# Exactly when an affine family reaches the arbitrary graph optimum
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


theorem even_attains (hn : S.card = 2*l+1) (ho : l % 2 = 1)
    (hr : R ⊆ S) (hc : R.card = 2*l) :
    Optimal S R (evenWords S) l l := by
  have hh : S.card = l+l+1 := by omega
  have hg := even_graph hr (by omega)
  have he : restrictTo R (tailFamily S l) = restrictTo R (tailFamily S l ∩ evenWords S) := by
    refine Subset.antisymm ?_ (image_mono _ inter_subset_left)
    rw [tail_traces hh hr]
    intro D hd
    apply mem_image.mpr
    rcases mem_insert.mp hd with rfl|hu
    · exact ⟨∅,mem_inter.mpr ⟨mem_tail.mpr (.inl rfl),mem_even.mpr ⟨empty_subset _,rfl⟩⟩,
        empty_inter _⟩
    obtain ⟨hs,hu⟩ := mem_cap.mp hu
    obtain ⟨E,he,hx⟩ := hg.full hs
    have hm := card_le_card (show D ⊆ E by rw [← hx]; exact inter_subset_right)
    rw [card_sdiff_of_subset hs] at hu
    have ht := (mem_even.mp he).2
    exact ⟨E,mem_inter.mpr ⟨mem_tail.mpr (.inr ⟨(mem_even.mp he).1,by omega⟩),he⟩,
      (inter_comm _ _).trans hx⟩
  have ht := (hg.tight _).mpr he
  rw [trace_size hh hr,hc,ite_eq_left (show l < 2*l by omega)] at ht
  have := central_even l
  exact ⟨hg,hh,by omega,by omega,by omega⟩

theorem affine_exact (hn : S.card = k+l+1) (hl : 2*l < S.card) (hp : 0 < l)
    (hg : Coset S G) :
    (tailFamily S k).card = distance (tailFamily S k) G + (2*l).choose l + 2 ↔
      S.card = 2*l+1 ∧ l % 2 = 1 ∧ G = evenWords S := by
  constructor
  · intro he
    obtain ⟨R,hr⟩ := hg.pivots
    have h : Optimal S R G k l := ⟨hr,hn,hp,hl,he⟩
    obtain ⟨hn,_,ho⟩ := h.parity hg
    exact ⟨hn,ho,h.unique hg⟩
  rintro ⟨hc,ho,rfl⟩
  obtain ⟨R,hr,ht⟩ := exists_subset_card_eq hl.le
  rw [show k = l by omega]
  exact (even_attains hc ho hr ht).cost

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
