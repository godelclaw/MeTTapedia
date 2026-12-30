import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbePeak

/-!
# Converting a small number of missing intersections into a cost allowance
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {H G W : Finset (Finset I)} {C : Finset I → Finset I} {D N : ℕ}


def missed (H : Finset (Finset I)) (C : Finset I → Finset I) (A : Finset I) :=
  H.filter fun B => B ≠ A ∧ Disjoint B (C A)

theorem repair_row (ht : ∀ A ∈ H, A.card = t) (ha : A ∈ H) (hd : Disjoint A (C A)) :
    ∃ B, Disjoint A B ∧ B.card ≤ (C A).card + (missed H C A).card ∧
      ∀ T ∈ H, T ≠ A → ∃ i ∈ T, i ∈ B := by
  have hh (T) (hm : T ∈ missed H C A) : ∃ i ∈ T, i ∉ A := by
    obtain ⟨hu,hn,_⟩ := mem_filter.mp hm
    exact not_subset.mp fun he => hn (eq_of_subset_of_card_le he
      ((ht _ ha).trans (ht _ hu).symm).le)
  by_cases hm : (missed H C A).Nonempty
  swap
  · refine ⟨C A,hd,Nat.le_add_right _ _,fun T ht hn => not_disjoint_iff.mp ?_⟩
    exact fun hd => hm ⟨T,mem_filter.mpr ⟨ht,hn,hd⟩⟩
  obtain ⟨T,hu⟩ := hm
  obtain ⟨i,_,_⟩ := hh T hu
  have : Nonempty I := ⟨i⟩
  choose! f hf hn using hh
  refine ⟨C A ∪ (missed H C A).image f,disjoint_union_right.mpr ⟨hd,?_⟩,
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _),?_⟩
  swap
  · intro T ht hne
    by_cases hw : Disjoint T (C A)
    · have he : T ∈ missed H C A := mem_filter.mpr ⟨ht,hne,hw⟩
      exact ⟨_,hf _ he,mem_union_right _ (mem_image_of_mem f he)⟩
    obtain ⟨i,hi,hu⟩ := not_disjoint_iff.mp hw
    exact ⟨i,hi,mem_union_left _ hu⟩
  refine disjoint_left.mpr fun i hi hu => ?_
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hu
  exact hn T ht hi

theorem repaired_peak (ht : ∀ A ∈ H, A.card = t) (hd : ∀ A ∈ H, Disjoint A (C A))
    (hm : ∀ A ∈ H, (missed H C A).card ≤ k) (load : Finset I → ℕ)
    (hc : ∀ A ∈ H, t + (C A).card + load A ≤ D) :
    ∑ A ∈ H, load A ≤ peak t (D+k) := by
  choose! Q hq hsize hmeet using fun A ha => repair_row ht ha (hd A ha)
  have he : Pairs H id Q := ⟨hq,fun A ha B hb hne => hmeet B hb A ha hne⟩
  refine he.peak load ht fun A ha => ?_
  have := hc A ha
  have := hsize A ha
  have := hm A ha
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
