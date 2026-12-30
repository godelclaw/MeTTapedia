import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderSparse

/-!
# Integer cycle sums and cancellation on the common edges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

variable {C D : Cycle R} {l x y u w H : ℕ}

def integral (R : X → X → Prop) (c : X → X → ℝ) (H : ℕ) :=
  ∀ i j, R i j → (∃ a : ℤ, c i j = a) ∧ |c i j| ≤ H

theorem integral.whole (h : integral R c H) (C : Cycle R) : ∃ a : ℤ, C.weight c = a := by
  choose v hv using fun i => (h _ _ (C.edge i)).1
  refine ⟨∑ i, v i,?_⟩
  rw [Int.cast_sum]
  exact sum_congr rfl fun i _ => hv i

theorem integral.positive (h : integral R c H) (C : Cycle R) (hp : 0 < C.weight c) :
    ∃ a : ℕ, 0 < a ∧ C.weight c = a := by
  obtain ⟨z,hz⟩ := h.whole C
  have hh : 0 < z := by exact_mod_cast hz ▸ hp
  exact ⟨z.toNat,by omega,hz.trans (by exact_mod_cast (Int.toNat_of_nonneg hh.le).symm)⟩

theorem integral.negative (h : integral R c H) (C : Cycle R) (hp : C.weight c < 0) :
    ∃ a : ℕ, 0 < a ∧ C.weight c = -(a:ℝ) := by
  obtain ⟨z,hz⟩ := h.whole C
  have hh : z < 0 := by exact_mod_cast hz ▸ hp
  exact ⟨(-z).toNat,by omega,hz.trans (by exact_mod_cast (show z = -↑(-z).toNat by omega))⟩

theorem integral.sum (h : integral R c H) {S : Finset (X × X)} (hs : S ⊆ support C) :
    |∑ e ∈ S, c e.1 e.2| ≤ S.card * (H:ℝ) := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const,nsmul_eq_mul] using
    sum_le_sum (s := S) (fun e he => (h _ _ (allowed (hs he)).1).2)

theorem integral.bound (h : integral R c H) (C : Cycle R) :
    |C.weight c| ≤ C.nodes.card * (H:ℝ) := by
  simpa only [length,← over_edges] using h.sum (Subset.refl (support C))

theorem integral.difference (h : integral R c H)
    (ht : (support C ∩ support D).card = l)
    (ha : C.nodes.card = l+x) (hb : D.nodes.card = l+y) :
    C.weight c - D.weight c ≤ (x+y : ℕ) * (H:ℝ) := by
  let S := support C ∩ support D
  have hh := h.sum (show support C \ S ⊆ support C from sdiff_subset)
  have hg := h.sum (show support D \ S ⊆ support D from sdiff_subset)
  rw [card_sdiff_of_subset inter_subset_left,length,ha,ht,Nat.add_sub_cancel_left] at hh
  rw [card_sdiff_of_subset inter_subset_right,length,hb,ht,Nat.add_sub_cancel_left] at hg
  rw [over_edges,over_edges,← sum_sdiff (show S ⊆ support C from inter_subset_left),
    ← sum_sdiff (show S ⊆ support D from inter_subset_right),Nat.cast_add]
  linarith [(abs_le.mp hh).2,(abs_le.mp hg).1]

theorem union_bound [Fintype X] (h : (branches C D).card ≤ 1) :
    C.nodes.card + D.nodes.card ≤ Fintype.card X + 1 + (support C ∩ support D).card := by
  have hi := card_le_card_sdiff_add_card (s := C.nodes ∩ D.nodes)
    (t := (support C ∩ support D).image Prod.fst)
  have hh := card_image_le (s := support C ∩ support D) (f := Prod.fst)
  have hm := card_union_add_card_inter C.nodes D.nodes
  have hu := card_le_univ (C.nodes ∪ D.nodes)
  unfold branches at h
  omega

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
