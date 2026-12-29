import Mettapedia.Combinatorics.WitnessRigidity.IsolationPairExtract

/-!
# Many disjoint cancellations when most columns are small
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead LabelCover
open scoped Classical

noncomputable section

variable {K Y : Type*} {F : K → Finset Y} {a b u q : ℕ} {S T : Finset Y}

variable {P A B : Finset (Finset Y)} {C : Finset K}

variable [Fintype Y]

def low (F : K → Finset Y) (C : Finset K) :=
  univ.filter (fun y => (signature F C y).card ≤ 1)

theorem low_kinds (F : K → Finset Y) (C : Finset K) :
    ((low F C).image (signature F C)).card ≤ C.card + 1 := by
  let f (i : K) : Finset K := {i}
  have hh : (low F C).image (signature F C) ⊆ insert ∅ (C.image f) := by
    intro S hs
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
    have hc := (mem_filter.mp hy).2
    rcases (signature F C y).eq_empty_or_nonempty with he|he
    · exact mem_insert.mpr (.inl he)
    have hpos := card_pos.mpr he
    obtain ⟨j,hj⟩ := card_eq_one.mp (show (signature F C y).card = 1 by omega)
    have hem : j ∈ signature F C y := by rw [hj];simp
    exact mem_insert.mpr (.inr (mem_image.mpr ⟨j,(mem_filter.mp hem).1,hj.symm⟩))
  exact (card_le_card hh).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))

theorem signature_sum (F : K → Finset Y) (C : Finset K) :
    ∑ y, (signature F C y).card = ∑ j ∈ C, (F j).card := by
  unfold signature
  simp_rw [← tick_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [tick_sum]
  congr 1
  ext
  simp

theorem low_count (h : ∀ j ∈ C, (F j).card ≤ q) :
    2 * Fintype.card Y ≤ 2*(low F C).card + C.card*q := by
  have hh (y : Y) (_ : y ∈ univ) :
      2 ≤ 2*tick (y ∈ low F C) + (signature F C y).card := by
    by_cases hy : y ∈ low F C
    · rw [tick_true hy];omega
    simp [low] at hy
    omega
  have hs := sum_le_sum hh
  rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,← mul_sum,tick_sum,
    signature_sum] at hs
  have he : univ.filter (fun y => y ∈ low F C) = low F C := by ext;simp
  rw [he] at hs
  have hu := sum_le_sum h
  rw [sum_const,smul_eq_mul] at hu
  omega

theorem low_pairs (h : ∀ j ∈ C, (F j).card ≤ q) :
    ∃ P, Bundles F C P 2 ∧
      2 * Fintype.card Y ≤ 4 * P.card + 2*C.card + 2 + C.card*q := by
  obtain ⟨P,hp,_,hc⟩ := pair_extract F C (low F C)
  have := low_kinds F C
  have := low_count h
  exact ⟨P,hp,by omega⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
