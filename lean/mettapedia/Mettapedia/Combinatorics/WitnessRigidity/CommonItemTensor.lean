import Mettapedia.Combinatorics.WitnessRigidity.CommonItemSlice

/-!
# Tensor rank lower bounds on both colours by restriction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonItem
open Finset
open scoped Classical

variable {I U K : Type*} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U] [Field K]

open Matrix BinaryCut JointRank

/-- A sum of n products of arbitrary local functions, each with a scalar coefficient. -/
def Decomposes (K : Type*) [Field K] (R : Input I U → Prop) (n : ℕ) :=
  ∃ (w : Fin n → K) (f : Fin n → I → Letter U → K),
    ∀ x, (if R x then (1:K) else 0) = ∑ j, w j * ∏ i, f j i (x i)

theorem split_pair {p q : I} (ne : p ≠ q) (f : I → Letter U → K)
    (x : Left U) (y : Right U) :
    (∏ i, f i (pair p q x y i)) =
    (∏ i ∈ (univ.erase q).erase p, f i full) * f p (word x.2.val) * f q (word y.1.val) := by
  rw [← prod_erase_mul _ _ (mem_univ q),← prod_erase_mul _ _
    (show p ∈ (univ.erase q) from mem_erase.mpr ⟨ne,mem_univ _⟩)]
  have e : ∀ i ∈ (univ.erase q).erase p, pair p q x y i = full := by
    intro i hi
    obtain ⟨a,b⟩ := mem_erase.mp hi
    simp [pair,a,(mem_erase.mp b).1]
  rw [prod_congr rfl (fun i hi => congrArg (f i) (e i hi))]
  simp [pair,ne.symm]

theorem flatten {R : Input I U → Prop} {n : ℕ} (h : Decomposes K R n)
    {p q : I} (ne : p ≠ q) :
    (table K (fun x y => R (pair p q x y))).rank ≤ n := by
  obtain ⟨w,f,ok⟩ := h
  let L : Matrix (Left U) (Fin n) K := Matrix.of fun x j =>
    w j * ((∏ i ∈ (univ.erase q).erase p, f j i full) * f j p (word x.2.val))
  let D : Matrix (Fin n) (Right U) K := Matrix.of fun j y => f j q (word y.1.val)
  have e : table K (fun x y => R (pair p q x y)) = L * D := by
    ext x y
    simp only [table,of_apply,ok,Matrix.mul_apply,L,D,split_pair ne,mul_assoc]
  rw [e]
  exact (rank_mul_le_left ..).trans (L.rank_le_card_width.trans_eq (Fintype.card_fin _))

theorem hit_rank_lower [Nontrivial I] {n : ℕ}
    (h : Decomposes K (hit (I := I) (U := U)) n) : 2^Fintype.card U - 1 ≤ n := by
  obtain ⟨p,q,ne⟩ := exists_pair_ne I
  have b := flatten h ne
  simp_rw [← pair_hit ne] at b
  rwa [section_rank] at b

theorem miss_rank_lower [Nontrivial I] {n : ℕ}
    (h : Decomposes K (miss (I := I) (U := U)) n) : 2^Fintype.card U ≤ n := by
  obtain ⟨p,q,ne⟩ := exists_pair_ne I
  have b := flatten h ne
  simp_rw [miss,← pair_hit ne] at b
  let l : Left U := (fun _ => (),⟨∅,by simp [sets]⟩)
  let r : Right U := (⟨∅,by simp [sets]⟩,())
  change (table K (opposite (service (P := Unit) (L := sets U) (F := sets U)))).rank ≤ n at b
  rw [complement K l r (by simp [service,l]) (by simp [service,r]),section_rank] at b
  omega

end Mettapedia.Combinatorics.WitnessRigidity.CommonItem
