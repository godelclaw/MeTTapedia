import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionDouble

/-!
# Certifying an optimal covering array from its labelled pair and triple counts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]

variable {f g : I → I} {witness : I → Bool}


structure Regular (V : Finset (Finset I)) (d : ℕ) (f g : I → I) (witness : I → Bool) : Prop where
  rows : ∀ T ∈ V, T.card = 4
  size : Fintype.card I+1 = 3*d
  large : 12 ≤ d
  localCounts : ∀ i, Double V i (f i) (g i) d (witness i)

theorem Regular.pairs (h : Regular V d f g witness) : CoverTwo V := by
  intro i j hi
  have hh := (h.localCounts i).counts j hi
  have hp : 0 < joint V i j := by rw [hh]; split <;> decide
  obtain ⟨T,ht⟩ := card_pos.mp hp
  exact ⟨_,mem_filter.mp ht⟩

theorem Regular.total (h : Regular V d f g witness) :
    4*V.card = Fintype.card I*d := by
  have hh := ArraySpread.weight_eq univ (column V)
  have he (i : I) := (weight_joint V i).trans (h.localCounts i).self
  have hf (x : ↥V) := (ArraySpread.column_degree V x).trans (h.rows _ x.property)
  simp only [ArraySpread.weight,he,hf,sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at hh
  exact (mul_comm ..).trans hh.symm

theorem Regular.base_eq (h : Regular V d f g witness) :
    base (Fintype.card I) 4 = d := by
  have := h.size
  unfold base
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem Regular.minimum (h : Regular V d f g witness)
    {B : Finset (Finset I)} (hb : CoverTwo B) (hw : ∀ T ∈ B, T.card ≤ 4) :
    V.card ≤ B.card := by
  have hh := schoenheim hb (by decide : 2 ≤ 4) hw
  rw [benchmark,h.base_eq,← h.total,ceilDiv_le_iff_le_mul (by decide : 0 < 4)] at hh
  omega

theorem Regular.array (h : Regular V d f g witness) : ArrayCovers V 2 := by
  have ht := h.total
  have hn := h.size
  have hd := h.large
  have hs : slack (Fintype.card I) V.card 4 = 0 := by rw [slack,h.base_eq,ht,Nat.sub_self]
  apply automatic h.pairs (by decide : 2 ≤ 4) (fun _ hh => (h.rows _ hh).le) (by omega)
  · rw [h.base_eq,hs]
    omega
  rw [h.base_eq,hs]
  nlinarith

theorem Regular.profile (h : Regular V d f g witness) (i : I) (t : ℕ) :
    visible V i t = curve (witness i) d t :=
  (h.localCounts i).profile (fun hi => by have := h.rows _ hi; simp at this) t

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
