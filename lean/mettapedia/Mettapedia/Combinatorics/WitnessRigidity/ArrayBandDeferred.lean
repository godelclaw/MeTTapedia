import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandPenalty

/-!
# Combining finite repairs with a common pool of deferred columns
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


def Deferred (V : Finset (Finset I)) (G : Finset I) (u : ℕ) (x : ℝ) :=
  ∃ R ⊆ G, ∃ A, Partial V (G \ R) u A ∧ (A.card:ℝ)*u+2*R.card ≤ x

theorem Deferred.mono (h : Deferred V G u x) (hh : x ≤ y) : Deferred V G u y := by
  obtain ⟨R,hr,A,ha,he⟩ := h
  exact ⟨R,hr,A,ha,he.trans hh⟩

theorem Deferred.defer (h : 2*(G.card:ℝ) ≤ x) : Deferred V G u x :=
  ⟨G,Subset.rfl,∅,⟨by simp,by simp⟩,by simpa⟩

theorem Deferred.union (hg : Deferred V G u x) (hh : Deferred V H u y) :
    Deferred V (G ∪ H) u (x+y) := by
  obtain ⟨R,hr,A,ha,he⟩ := hg
  obtain ⟨T,ht,B,hb,hf⟩ := hh
  refine ⟨R ∪ T,union_subset_union hr ht,A ∪ B,⟨?_,?_⟩,?_⟩
  · intro S hs
    exact (mem_union.mp hs).elim (ha.small _) (hb.small _)
  · intro i hi j hd
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨S,hs,hh⟩ := ha.repairs i
        (mem_sdiff.mpr ⟨hi,fun h => hn (mem_union_left _ h)⟩) j hd
      exact ⟨_,mem_union_left _ hs,hh⟩
    obtain ⟨S,hs,hh⟩ := hb.repairs i
      (mem_sdiff.mpr ⟨hi,fun h => hn (mem_union_right _ h)⟩) j hd
    exact ⟨_,mem_union_right _ hs,hh⟩
  have hc : ((A ∪ B).card:ℝ) ≤ A.card + (B.card:ℝ) := by exact_mod_cast card_union_le A B
  have hq : ((R ∪ T).card:ℝ) ≤ R.card + (T.card:ℝ) := by exact_mod_cast card_union_le R T
  linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) u)]

theorem Deferred.finish [Fintype I] (hg : Deferred V univ u x)
    (hv : Recognizes V u) (hn : 2 ≤ Fintype.card I) (hu : 0 < u)
    (ht : 0 < t) (hm : V.card ≤ t^3) :
    ∃ B, V ⊆ B ∧ ArrayCovers B 2 ∧ (∀ T ∈ B, T.card ≤ u) ∧
      ((B.card - V.card : ℕ) : ℝ)*u ≤ x+(6*(t:ℝ)+1)*u := by
  obtain ⟨R,_,A,ha,he⟩ := hg
  obtain ⟨C,hc,hC⟩ := two_digits hv R hu ht hm
  obtain ⟨B,hs,hb,hw,hh⟩ := ArrayUpgrade.finish hv hn (hc.combine ha) (hc.join ha).small
  have ht' : ((B.card - V.card:ℕ):ℝ) ≤ (C.card:ℝ)+A.card+1 := by
    exact_mod_cast (show B.card-V.card ≤ C.card+A.card+1 from by
      have := card_union_le C A
      omega)
  have he' : (C.card:ℝ)*u < 2*(R.card:ℝ)+6*t*u := by exact_mod_cast hC
  refine ⟨B,hs,hb,hw,?_⟩
  linarith [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) u)]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
