import Mettapedia.Combinatorics.WitnessRigidity.CubicTestExchange

/-!
# Four factors require at least nine terms

After removing one pair we would have six terms left in three thin
blocks. Two exchanges add distinct indices to the same final pair,
forcing four terms into one plane.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubicTest
open Finset
open scoped Classical

variable {I : Type*} {a b c d : Probe I} {s t u : Finset I}
variable {w f g : I → ℚ} {L : List (Probe I)} {i j k : I}

theorem exclude_six (p : Costs s [a,b,c]) (six : s.card = 6)
    (pa : Thin a s) (pb : Thin b s) (pc : Thin c s) : False := by
  obtain ⟨t,sub,cross⟩ := pa.pick (by omega)
  have size : (s \ t).card = 4 := by rw [card_sdiff_of_subset sub,cross.size,six]
  obtain ⟨u,inc,cross'⟩ := (pb.sub (sdiff_subset (t := t))).pick size.ge
  have us : u ⊆ s := inc.trans sdiff_subset
  have size' : (s \ u).card = 4 := by rw [card_sdiff_of_subset us,cross'.size,six]
  have sep (i) (mi : i ∈ t) : i ∉ u := fun h => (mem_sdiff.mp (inc h)).2 mi
  have sub' : t ⊆ s \ u := fun i mi => mem_sdiff.mpr ⟨sub mi,sep i mi⟩
  obtain ⟨i,hi,fi⟩ := exchange (p.swap.drop cross'.kill) size' sub' cross
  obtain ⟨j,hj,fj⟩ := exchange (p.drop cross.kill) size inc cross'
  rw [sdiff_sdiff_comm] at fi
  have two : ((s \ t) \ u).card = 2 := by rw [card_sdiff_of_subset inc,cross'.size,size]
  obtain ⟨k,hk⟩ := card_pos.mp (by omega : 0 < ((s \ t) \ u).card)
  have flat := fi.join fj (mem_insert_of_mem hk) (mem_insert_of_mem hk)
  have le := pc (insert i (insert j ((s \ t) \ u)))
    (insert_subset (sub hi) (insert_subset (us hj) (sdiff_subset.trans sdiff_subset)))
    (flat.inc (insert_subset (mem_union_left _ (mem_insert_self _ _)) subset_union_right))
  have ij : i ≠ j := fun e => sep i hi (e.symm ▸ hj)
  have ni : i ∉ (s \ t) \ u := fun m => (mem_sdiff.mp (mem_sdiff.mp m).1).2 hi
  have nj : j ∉ (s \ t) \ u := fun m => (mem_sdiff.mp m).2 hj
  rw [card_insert_of_notMem (by simp [ij,ni]),card_insert_of_notMem nj,two] at le
  omega

theorem four (s : Finset I) (p : Costs s [a,b,c,d]) : 9 ≤ s.card := by
  by_contra! h
  have eight := exclude_small p (by omega)
  obtain ⟨t,sub,size,kill⟩ := two_among_four a (s := s) (by omega)
  exact exclude_six (p.drop kill) (by rw [card_sdiff_of_subset sub,size,eight])
    (Thin.sub (fun _ => thin p.swap eight) sdiff_subset)
    (Thin.sub (fun _ => thin p.left.swap eight) sdiff_subset)
    (Thin.sub (fun _ => thin p.right.left.swap eight) sdiff_subset)

end Mettapedia.Combinatorics.WitnessRigidity.CubicTest
