import Mettapedia.Combinatorics.WitnessRigidity.SliceCount

/-!
# Changing the orientation of latent bits

Complementing latent bits changes the polarity of all their occurrences.
This operation preserves the encoded family. It turns any ternary
equation into a cardinality residue, and identifies the two four-bit
descriptions of the second weight.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
  {D : CopyMap ι J} {U S z : Finset J} {f : Finset ι → F} {A B : Finset (Finset J)}

def invertSet (U : Finset J) (t : J → Bool) (z : Finset J) : Finset J :=
  U.filter fun j => flip (t j) (bit F j z) = 1

theorem inverted_bit (t : J → Bool) (j : J) (hj : j ∈ U) (z : Finset J) :
    bit F j (invertSet U t z) = flip (t j) (bit F j z) := by
  rcases (is_bit _).mp (flip_bit (t j) (bit_ok j z)) with e|e
  · have hn : j ∉ invertSet U t z := by simp [invertSet,e]
    rw [bit,ite_eq_right hn,e]
  · have hp : j ∈ invertSet U t z := by simp [invertSet,hj,e]
    rw [bit,ite_eq_left hp,e]

theorem invertSet_twice (t : J → Bool) (hz : z ⊆ U) :
    invertSet U t (invertSet U t z) = z := by
  apply ext_bit (K := F)
  intro j
  by_cases hj : j ∈ U
  · rw [inverted_bit t j hj, inverted_bit t j hj, flip_twice]
  · have hn : j ∉ invertSet U t (invertSet U t z) := fun h => hj (mem_filter.mp h).1
    simp [bit,hn,notMem_mono hz hj]

def CopyMap.reorient (D : CopyMap ι J) (U : Finset J) (t : J → Bool) : CopyMap ι J :=
  ⟨D.label,fun i => if D.label i ∈ U then xor (D.inverted i) (t (D.label i)) else D.inverted i⟩

theorem CopyMap.reorient_out (D : CopyMap ι J) (t : J → Bool) (hz : z ⊆ U) :
    (D.reorient U t).out (invertSet U t z) = D.out z := by
  apply ext_bit (K := F)
  intro i
  rw [CopyMap.read,CopyMap.read]
  by_cases h : D.label i ∈ U
  · simp only [reorient,ite_eq_left h,inverted_bit t _ h]
    exact (show ∀ b c : Bool, ∀ u : F, flip (xor b c) (flip c u) = flip b u by decide) _ _ _
  · have hn : D.label i ∉ invertSet U t z := fun he => h (mem_filter.mp he).1
    simp [reorient,h,bit,hn,notMem_mono hz h]

omit [DecidableEq ι] in
theorem Encodes.reorient (h : Encodes f D U A)
    (t : J → Bool) (hb : ∀ z ∈ B, z ⊆ U)
    (he : ∀ z ⊆ U, z ∈ A ↔ invertSet U t z ∈ B) :
    Encodes f (D.reorient U t) U B := by
  classical
  refine ⟨h.odd,hb,?_⟩
  intro x
  rw [h.eq]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,(he v (h.active _ hv)).mp hv,D.reorient_out t (h.active _ hv)⟩
  · rintro ⟨v,hv,rfl⟩
    have hu := hb _ hv
    have hsub : invertSet U t v ⊆ U := filter_subset _ _
    have hit := (he _ hsub).mpr (by rwa [invertSet_twice _ hu])
    exact ⟨_,hit,(D.reorient_out t hsub).symm.trans (by rw [invertSet_twice _ hu])⟩

def row (U : Finset J) (a : J → F) (b : F) : Finset (Finset J) :=
  U.powerset.filter fun z => (∑ j ∈ z, a j) = b

omit [DecidableEq J] in
theorem mem_row {a : J → F} {b : F} :
    z ∈ row U a b ↔ z ⊆ U ∧ (∑ j ∈ z, a j) = b := by simp [row]

def nonzero (U : Finset J) (a : J → F) : Finset J := U.filter fun j => a j ≠ 0

def turn (a : F) : Bool := decide (a = -1)

private theorem normalize_bit (a v : F) (ha : a ≠ 0) :
    flip (turn a) v = a * v + flip (turn a) 0 := by
  revert a v
  decide

theorem normalize_count (a : J → F) (hz : z ⊆ U) :
    (((invertSet U (fun j => turn (a j)) z ∩ nonzero U a).card : ℕ) : F) =
      (∑ j ∈ z, a j) + ∑ j ∈ nonzero U a, flip (turn (a j)) 0 := by
  have he (j) (hj : j ∈ nonzero U a) :
      bit F j (invertSet U (fun j => turn (a j)) z) =
        a j * bit F j z + flip (turn (a j)) 0 := by
    obtain ⟨hU,ha⟩ := mem_filter.mp hj
    rw [inverted_bit _ j hU,normalize_bit _ _ ha]
  rw [← bit_sum,sum_congr rfl he,sum_add_distrib]
  congr 1
  unfold nonzero
  rw [sum_filter_of_ne (by intro j _ hj hn; exact hj (by rw [hn,zero_mul]))]
  simp only [bit, mul_ite, mul_one, mul_zero]
  rw [sum_ite_mem U z a,inter_eq_right.mpr hz]

omit [DecidableEq ι] in
theorem Encodes.normalize {a : J → F} {b : F} (h : Encodes f D U (row U a b)) :
    ∃ (D' : CopyMap ι J) (c : F), Encodes f D' U (slice U (nonzero U a) c) := by
  refine ⟨_,b + ∑ j ∈ nonzero U a, flip (turn (a j)) 0,
    h.reorient (fun j => turn (a j)) (fun _ hz => (mem_slice.mp hz).1) ?_⟩
  intro z hz
  rw [mem_row,mem_slice,normalize_count a hz]
  simp [hz,show invertSet U (fun j => turn (a j)) z ⊆ U from filter_subset _ _]

omit [DecidableEq ι] in
theorem Encodes.complement {a : F} (h : Encodes f D U (slice U S a)) (hs : S ⊆ U) :
    ∃ D' : CopyMap ι J, Encodes f D' U (slice U S (S.card - a)) := by
  refine ⟨_,h.reorient (fun _ => true) (fun _ hz => (mem_slice.mp hz).1) ?_⟩
  intro z hz
  have he : invertSet U (fun _ => true) z ⊆ U := filter_subset _ _
  rw [mem_slice,mem_slice,and_iff_right hz,and_iff_right he,← bit_sum,← bit_sum]
  have e (j) (hj : j ∈ S) :
      bit F j (invertSet U (fun _ => true) z) = 1 - bit F j z :=
    inverted_bit _ _ (hs hj) _
  rw [sum_congr rfl e,sum_sub_distrib]
  simp

end Mettapedia.Combinatorics.WitnessRigidity
