import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveAttainment

/-!
# Distance improves over the best face by zero or two words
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


theorem power_even (hn : 0 < n) : ∃ t : ℕ, 2^n = 2*t := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ⟨2^k,by rw [hk,pow_succ,mul_comm]⟩

theorem middle_even (hl : 0 < l) : (2*l).choose l % 2 = 0 := by
  have hh := central_even l
  obtain ⟨t,ht⟩ := power_even (show 0 < 2*l by omega)
  omega

theorem integer_gap (hn : S.card = k+l+1) (hl : 2*l < S.card) (hp : 0 < l)
    (h : Transversal S R G) (hne : ¬ Optimal S R G k l) :
    (tailFamily S k).card ≤ distance (tailFamily S k) G + (2*l).choose l := by
  have ha := graph_lower hn hl.le h
  have hh := overlap_cost (tailFamily S k) G
  have ht := middle_even hp
  have hh' : (tailFamily S k).card ≠ distance (tailFamily S k) G + (2*l).choose l + 2 :=
    fun he => hne ⟨h,hn,hp,hl,he⟩
  rcases Nat.eq_zero_or_pos R.card with hz|hz
  · have hc := card_le_card (show tailFamily S k ∩ G ⊆ G from inter_subset_right)
    rw [h.size,hz,pow_zero] at hh hc
    have := Nat.choose_pos (show l ≤ 2*l by omega)
    omega
  obtain ⟨_,hv⟩ := power_even hz
  rw [h.size,hv] at hh
  omega

theorem face_lower (hn : S.card = k+l+1) (hl : 2*l < S.card) (hp : 0 < l)
    (hz : Z ⊆ S) (hr : R ⊆ S) :
    (tailFamily S k).card ≤ distance (tailFamily S k) (face Z R) + (2*l).choose l :=
  integer_gap hn hl hp (face_graph hz hr) Optimal.not_face

theorem affine_other (hn : S.card = k+l+1) (hl : 2*l < S.card) (hp : 0 < l)
    (hg : Coset S G) (ho : ¬ (S.card = 2*l+1 ∧ l % 2 = 1 ∧ G = evenWords S)) :
    (tailFamily S k).card ≤ distance (tailFamily S k) G + (2*l).choose l := by
  obtain ⟨R,hr⟩ := hg.pivots
  exact integer_gap hn hl hp hr fun h => ho ((affine_exact hn hl hp hg).mp h.cost)

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
