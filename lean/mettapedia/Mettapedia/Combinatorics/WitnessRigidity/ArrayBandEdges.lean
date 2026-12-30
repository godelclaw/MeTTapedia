import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandRoot

/-!
# Small caps and bounded ratios use direct repairs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}

variable {f : I → ℕ} {P : Finset ℕ}

variable {D : Finset (Fin b × Fin b)} {z : I → Fin b × Fin b}

open Real

variable {x y δ α β ε ρ κ : ℝ}

variable [Fintype I]


def cone (V : Finset (Finset I)) (i : I) := univ.filter fun j => column V i ⊆ column V j

theorem cone_size (hv : Recognizes V u) (i : I) : (cone V i).card ≤ u := by
  obtain ⟨R,hr,hi,_⟩ := hv.meets i i
  apply le_trans _ (hv.small R hr)
  apply card_le_card
  intro j hj
  exact column_mem.mp ((mem_filter.mp hj).2
    (column_mem.mpr hi : (⟨R,hr⟩ : ↥V) ∈ column V i))

theorem cone_lt (hv : Recognizes V u) (h : Deficit V i j) :
    (cone V j).card < (cone V i).card := by
  apply card_lt_card
  refine ⟨fun k hk => mem_filter.mpr ⟨mem_univ _,h.2.trans (mem_filter.mp hk).2⟩,?_⟩
  intro he
  have hh : i ∈ cone V i := mem_filter.mpr ⟨mem_univ _,Subset.rfl⟩
  exact h.1 (hv.inj (Subset.antisymm h.2 (mem_filter.mp (he hh)).2))

theorem narrow_cap (hv : Recognizes V u) (hn : 2 ≤ Fintype.card I)
    (hu : 0 < u) (he : x*u = Fintype.card I) :
    ∃ B, V ⊆ B ∧ ArrayCovers B 2 ∧ (∀ T ∈ B, T.card ≤ u) ∧
      ((B.card - V.card : ℕ) : ℝ) ≤ x+u+2 := by
  let f : I → Fin (u+1) := fun i => ⟨(cone V i).card,Nat.lt_succ_iff.mpr (cone_size hv i)⟩
  have hd (i j) (hh : Deficit V i j) : f i ≠ f j :=
    fun h => (cone_lt hv hh).ne (congrArg Fin.val h.symm)
  obtain ⟨A,ha,hw,hc⟩ := repairs_of_code (V := V) univ f hu
    (by decide : 0 < 1) (t := u+1) (by simp)
    (fun i j hh => ⟨mem_univ _,Or.inr (hd i j hh)⟩)
  rw [card_univ,one_mul] at hc
  obtain ⟨B,hs,hB,hv',hk⟩ := ArrayUpgrade.finish hv hn ha hw
  have hh : (B.card-V.card)*u ≤ Fintype.card I+(u+2)*u := by
    have := Nat.mul_le_mul_right u (show B.card-V.card ≤ A.card+1 by omega)
    linarith [Nat.mul_le_mul_left (u+1) (Nat.sub_le u 1)]
  refine ⟨B,hs,hB,hv',?_⟩
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < u by exact_mod_cast hu)
  rw [add_assoc,add_mul,he]
  exact_mod_cast hh

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
