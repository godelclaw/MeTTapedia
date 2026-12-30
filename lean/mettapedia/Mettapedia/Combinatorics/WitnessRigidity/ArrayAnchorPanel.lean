import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorRemainder

/-!
# One or two incidences per object with a quantitative saving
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


theorem combined (D : Finset (Fin r)) (hb : b = 6*p) (hl : b^2+b ≤ l)
    (hd : 1 ≤ D.card) (hh : D.card ≤ b)
    (hs : Slots b r l t w) (hg : Proper V G z) (hz : ∀ i ∈ G, z i < s^2)
    (hc : 0 < s) (hk : 0 < k) (hw : 0 < w)
    (hm : G.card+k ≤ w*k) (ht : 2*(G.card+s*k) ≤ t*k) :
    ∃ (F : Mask r l → Fin t → Finset I),
      (∀ y c i, i ∈ F y c → i ∈ G ∧ permits D b (level b w (z i)) y) ∧
      (∀ y c, (F y c).card ≤ k) ∧
      (∀ i ∈ G, ∀ j, Deficit V i j → ∃ y c, i ∈ F y c ∧ j ∉ F y c) ∧
      b * (∑ y, ∑ c, (F y c).card) + (∑ i ∈ G, score b D.card w z i) ≤ 2*b*G.card := by
  obtain ⟨Q,x,hQ,hx,hf⟩ := masks D hb hl hd hh hs
  obtain ⟨H,hH,hp,B,hB,hb'⟩ := choose_levels hQ hm hk hw le_rfl hg
    (fun _ _ => level_small (by omega) _ _)
  have he : (G \ H).card + H.card = G.card := card_sdiff_add_card_eq_card hH
  obtain ⟨A,hA,ha⟩ := remainder (G := G \ H)
    (fun i hi j hj => hg i (sdiff_subset hi) j (sdiff_subset hj))
    (fun i hi => hz i (sdiff_subset hi)) hc hk hx (t := t)
    (by linarith) w
  have hj : Disjoint ((range b).biUnion Q) (reserved x t) := by
    apply disjoint_left.mpr
    intro y hy hh
    obtain ⟨e,he,hy⟩ := mem_biUnion.mp hy
    exact hf _ (mem_range.mp he) _ hy (mem_singleton.mp (mem_product.mp hh).1).symm
  have h := hB.union hA hj
  rw [union_sdiff_of_subset hH] at h
  refine ⟨fun y c => B (y,c) ∪ A (y,c),?_,fun y c => h.cap (y,c),?_,?_⟩
  · intro y c i hi
    have := h.inside (y,c) i hi
    exact ⟨this.1,this.2.1⟩
  · intro i hi j hd
    obtain ⟨⟨y,c⟩,hy⟩ := h.hit i hi j hd
    exact ⟨y,c,hy⟩
  have hm' := (load_union B A).trans (Nat.add_le_add hb' ha)
  unfold load at hm'
  rw [Fintype.sum_prod_type] at hm'
  linarith [Nat.mul_le_mul_left b hm',congrArg (b * ·) he]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
