import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveLayerTie

/-!
# The exact best dimension and distance when arbitrary completions are allowed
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


theorem graph_lower (hn : S.card = k+l+1) (hl : 2*l ≤ S.card)
    (h : Transversal S R G) :
    (tailFamily S k).card ≤ distance (tailFamily S k) G + (2*l).choose l + 2 := by
  have hh := h.price (tailFamily S k)
  rw [trace_size hn h.sites] at hh
  have := sparse_bound h.sites hl
  split at hh <;> omega

theorem graph_equality (hn : S.card = k+l+1) (hl : 2*l ≤ S.card)
    (h : Transversal S R G)
    (he : (tailFamily S k).card = distance (tailFamily S k) G + (2*l).choose l + 2) :
    l < R.card ∧ 2*l ≤ R.card + 1 ∧ R.card ≤ 2*l ∧
      restrictTo R (tailFamily S k) = restrictTo R (tailFamily S k ∩ G) := by
  have hh := h.price (tailFamily S k)
  have hc := trace_size hn h.sites
  have hs := sparse_bound h.sites hl
  have ha : l < R.card := by
    by_contra ht
    rw [ite_eq_right ht] at hc
    omega
  rw [ite_eq_left ha] at hc
  obtain ⟨hb,hd⟩ := sparse_tie h.sites hl (by omega)
  exact ⟨ha,hb,hd,(h.tight _).mp (by omega)⟩

theorem graph_min (hn : S.card = k+l+1) (hl : 2*l ≤ S.card) (hp : 0 < l) :
    ∃ R G, Transversal S R G ∧ R.card = 2*l ∧
      (tailFamily S k).card = distance (tailFamily S k) G + (2*l).choose l + 2 ∧
      ∀ T H, Transversal S T H →
        distance (tailFamily S k) G ≤ distance (tailFamily S k) H := by
  obtain ⟨R,hr,hc⟩ := exists_subset_card_eq hl
  obtain ⟨G,hg,he⟩ := nearest_graph (tail_in S k) hr
  rw [trace_size hn hr,hc,ite_eq_left (show l < 2*l by omega)] at he
  have := central_even l
  refine ⟨R,G,hg,hc,by omega,fun T H hh => ?_⟩
  have := graph_lower hn hl hh
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
