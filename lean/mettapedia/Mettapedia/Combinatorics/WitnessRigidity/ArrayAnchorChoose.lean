import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorEmbed

/-!
# Paying for all singleton tests in a support
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {h e v : ℕ}

variable {D E : Finset (Fin r)} {x y : Mask r l}

variable {f : ℕ}

variable {G H : Finset I} {z : I → ℕ}

variable {Q : ℕ → Finset (Mask r l × Fin t)}


def license (D : Finset (Fin r)) (b w : ℕ) (z : I → ℕ)
    (i : I) (y : Mask r l × Fin t) := permits D b (level b w (z i)) y.1

def score (b h w : ℕ) (z : I → ℕ) (i : I) := points b h (level b w (z i))

theorem choose_level (hp : Packing D b w b Q) (hs : G.card+k ≤ w*k)
    (hk : 0 < k) (hw : 0 < w) (he : e < b)
    (hg : Proper V G z) (hl : ∀ i ∈ G, level b w (z i) = e) :
    ∃ H ⊆ G, (∑ i ∈ G, score b D.card w z i) ≤ b * H.card ∧
      ∃ F, Placed V H k (license D b w z) (Q e) F ∧ load F ≤ H.card := by
  obtain ⟨H,hH,hh,A,ha,hi,hA,hc⟩ := single_level G hs hk hw he D.card hg hl
  have ht (i) (hi : i ∈ H) (x) (hx : x ∈ Q e) : license D b w z i x := by
    unfold license
    rw [hl _ (hH hi)]
    exact .inl (hp.inside e he x hx)
  obtain ⟨F,hF,hc⟩ := place ha hi (hc.trans_eq (hp.size e he).symm) ht
  refine ⟨H,hH,?_,F,hF,hc.le.trans hA⟩
  have hm : ∑ i ∈ G, score b D.card w z i = ∑ _i ∈ G, points b D.card e :=
    sum_congr rfl fun i hi => by rw [score,hl _ hi]
  rwa [hm,sum_const,smul_eq_mul,mul_comm]

theorem choose_levels (hp : Packing D b w b Q) (hs : G.card+k ≤ w*k)
    (hk : 0 < k) (hw : 0 < w) (hn : n ≤ b)
    (hg : Proper V G z) (hl : ∀ i ∈ G, level b w (z i) < n) :
    ∃ H ⊆ G, (∑ i ∈ G, score b D.card w z i) ≤ b * H.card ∧
      ∃ F, Placed V H k (license D b w z) ((range n).biUnion Q) F ∧
        load F ≤ H.card := by
  induction n generalizing G with
  | zero =>
    have he : G = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => Nat.not_lt_zero _ (hl i hi)
    exact ⟨∅,empty_subset _,by simp [he],_,Placed.zero,by simp [load]⟩
  | succ n ih =>
    let T := G.filter fun i => level b w (z i) = n
    have ht : T ⊆ G := filter_subset ..
    have hc (S) (h : S ⊆ G) : S.card+k ≤ w*k :=
      (Nat.add_le_add_right (card_le_card h) k).trans hs
    have ha (i) (hi : i ∈ G \ T) : level b w (z i) < n := by
      obtain ⟨hi,hh⟩ := mem_sdiff.mp hi
      have hh' : level b w (z i) ≠ n := fun he => hh (mem_filter.mpr ⟨hi,he⟩)
      have := hl i hi
      omega
    obtain ⟨S,hS,hs,F,hF,hf⟩ := ih (hc _ sdiff_subset) (by omega)
      (fun i hi j hj => hg i (sdiff_subset hi) j (sdiff_subset hj)) ha
    obtain ⟨U,hU,hu,B,hB,hb⟩ := choose_level hp (hc _ ht) hk hw hn
      (fun i hi j hj => hg i (ht hi) j (ht hj)) (fun _ hi => (mem_filter.mp hi).2)
    have hd : Disjoint S U := disjoint_left.mpr fun i hi hi' =>
      (mem_sdiff.mp (hS hi)).2 (hU hi')
    have hj : Disjoint ((range n).biUnion Q) (Q n) := by
      apply disjoint_left.mpr
      intro x hx hh
      obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
      exact disjoint_left.mp (hp.free n hn e (mem_range.mp he)) hx hh
    refine ⟨S ∪ U,union_subset (hS.trans sdiff_subset) (hU.trans ht),?_,fun x => F x ∪ B x,?_,?_⟩
    · rw [card_union_of_disjoint hd,mul_add,← sum_sdiff ht]
      exact Nat.add_le_add hs hu
    · rw [range_add_one,biUnion_insert,union_comm (Q n)]
      exact hF.union hB hj
    rw [card_union_of_disjoint hd]
    exact (load_union ..).trans (Nat.add_le_add hf hb)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
