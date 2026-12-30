import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesPrime

/-!
# Monotonicity of the Kraft sum under rank-bounded refinements
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PairGround PersistentProbe

def avoid (G : Finset (Finset I)) (S : Finset I) := G.filter (Disjoint S)

theorem Minimal.reduce (h : Minimal G T) (hs : S ⊆ T) :
    Minimal (avoid G S) (T \ S) := by
  constructor
  · intro E he
    obtain ⟨he,hd⟩ := mem_filter.mp he
    obtain ⟨i,hi,hi'⟩ := h.cover _ he
    exact ⟨_,mem_sdiff.mpr ⟨hi,disjoint_right.mp hd hi'⟩,hi'⟩
  intro X hx hc
  have hh : Cover G (S ∪ X) := by
    intro E he
    by_cases hd : Disjoint S E
    · obtain ⟨i,hi,hi'⟩ := hc E (mem_filter.mpr ⟨he,hd⟩)
      exact ⟨_,mem_union_right _ hi,hi'⟩
    obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp hd
    exact ⟨_,mem_union_left _ hi,hi'⟩
  have hu := h.least _ (union_subset hs (hx.trans sdiff_subset)) hh
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  exact (mem_union.mp (hu hi)).resolve_left hn

theorem kraft_above (ha : ∀ E ∈ G, E.card ≤ a) (hm : ∀ T ∈ H, Minimal G T)
    (hb : ∀ T ∈ H, T.card ≤ b) (S : Finset I) :
    (∑ T ∈ H.filter (S ⊆ ·), a^(b-T.card)) ≤ a^(b-S.card) := by
  let L := H.filter (S ⊆ ·)
  have ht (T) (h : T ∈ L) := mem_filter.mp h
  have hi : Set.InjOn (fun T => T \ S) L := by
    intro T hT X hX he
    change T \ S = X \ S at he
    exact (sdiff_union_of_subset (ht _ hT).2).symm.trans
      ((congrArg (· ∪ S) he).trans (sdiff_union_of_subset (ht _ hX).2))
  have hr : ∀ X ∈ L.image (· \ S), Minimal (avoid G S) X := by
    intro X hx
    obtain ⟨T,ht',rfl⟩ := mem_image.mp hx
    obtain ⟨h,h'⟩ := ht _ ht'
    exact (hm _ h).reduce h'
  have hs : ∀ X ∈ L.image (· \ S), X.card ≤ b-S.card := by
    intro X hx
    obtain ⟨T,ht',rfl⟩ := mem_image.mp hx
    obtain ⟨h,h'⟩ := ht _ ht'
    rw [card_sdiff_of_subset h']
    exact Nat.sub_le_sub_right (hb _ h) _
  apply le_trans _ (kraft (fun _ hz => ha _ (mem_filter.mp hz).1) hr hs)
  rw [sum_image hi]
  apply le_of_eq
  refine sum_congr rfl fun T h => ?_
  have h' := (ht _ h).2
  rw [card_sdiff_of_subset h', show b-S.card-(T.card-S.card)=b-T.card by
    have := card_le_card h'; omega]

theorem kraft_refine (ha : ∀ E ∈ G, E.card ≤ a) (hm : ∀ T ∈ H, Minimal G T)
    (hb : ∀ T ∈ H, T.card ≤ b) (W : Finset (Finset I)) (hw : ∀ T ∈ H, Positive W T) :
    (∑ T ∈ H, a^(b-T.card)) ≤ ∑ S ∈ W, a^(b-S.card) := by
  apply le_trans _ (sum_le_sum (s := W) fun S _ => kraft_above ha hm hb S)
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro T ht
  obtain ⟨S,hs,h⟩ := hw _ ht
  exact le_trans (by simp [h]) (single_le_sum
    (f := fun S => if S ⊆ T then a^(b-T.card) else 0) (fun _ _ => Nat.zero_le _) hs)

theorem kraft_antitone (ha : ∀ E ∈ G, E.card ≤ a)
    (hb : ∀ T ∈ blocker G, T.card ≤ b) (hs : H ⊆ G) :
    (∑ T ∈ blocker G, a^(b-T.card)) ≤ ∑ T ∈ blocker H, a^(b-T.card) := by
  apply kraft_refine ha (fun _ => mem_blocker.mp) hb
  intro T ht
  exact hit.mpr fun E he => (mem_blocker.mp ht).cover E (hs he)

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
