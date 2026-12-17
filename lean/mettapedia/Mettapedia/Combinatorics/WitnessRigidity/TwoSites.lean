import Mettapedia.Combinatorics.WitnessRigidity.SelectorOptimal

/-!
# Two input bits can force an illegal output

Consider an affine formula for one of the Boolean outputs. If the
output is neither pinned nor a signed copy, there are two nonzero
coefficients. At least one of them lies outside any full projection.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Syndrome

open QuadraticCut

variable {ι : Type*} [DecidableEq ι] {M : Finset (Finset ι)}
  {S Y H X T x y : Finset ι} {i j : ι} {b : F} {d : ι → F} {q f : Finset ι → F}

theorem pair_hits (ij : i ≠ j) (di : d i ≠ 0) (dj : d j ≠ 0) (v : F) :
    ∃ t ⊆ ({i,j} : Finset ι), total d t = v := by
  by_contra! no
  apply rectangle 0 (d i) 0 (d j) v (Ne.symm di) (Ne.symm dj)
  · simpa [total] using no ∅ (empty_subset _)
  · simpa [total] using no {j} (by simp)
  · simpa [total] using no {i} (by simp)
  simpa [total,ij] using no {i,j} (Subset.refl _)

theorem one_read (h : ∀ z ∈ M, bit F i z = b + total d (z ∩ S))
    (small : (S.filter fun j => d j ≠ 0).card ≤ 1) : Wired M S i := by
  have g : Unary (fun _ : ι => (0:F)) S d :=
    ⟨0,by simpa [ne_comm] using small⟩
  exact g.wired 0 h (by simp [total])

theorem Outputs.pair (out : Outputs M S) (bad : ¬ CopyBasis M S) (s : Y ⊆ S)
    (full : Full M Y) :
    ∃ (b : F) (d : ι → F) (i j : ι), i ∈ S \ Y ∧ j ∈ S ∧ i ≠ j ∧ d i ≠ 0 ∧ d j ≠ 0 ∧
      ∀ x ∈ projection M S, b + total d x ≠ (2:F) := by
  have miss : ∃ k, ¬ Wired M S k := by
    by_contra! no
    exact bad no
  obtain ⟨k,hn⟩ := miss
  obtain ⟨b,d,e⟩ := out k
  have nz (x) (hx : x ∈ projection M S) : b + total d x ≠ 2 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [← e z hz]
    exact bit_ok _ _
  have over : ∃ i ∈ S \ Y, d i ≠ 0 := by
    by_contra! zero
    have r (z) (hz : z ∈ M) : bit F k z = b + total d (z ∩ Y) := by
      rw [e z hz,decompose s,show total d (z ∩ (S \ Y)) = 0 from
        sum_eq_zero fun j hj => zero j (mem_inter.mp hj).2,zero_add]
    have w : (Y.filter fun i => d i ≠ 0).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨iy,di⟩ := mem_filter.mp hi
      obtain ⟨jy,dj⟩ := mem_filter.mp hj
      by_contra ne
      obtain ⟨t,le,g⟩ := pair_hits ne di dj (2-b)
      obtain ⟨z,hz,a⟩ := full t (le.trans (insert_subset iy (singleton_subset_iff.mpr jy)))
      apply bit_ok k z
      rw [r z hz,a,g,add_sub_cancel]
    obtain ⟨u,h|⟨j,hj,h⟩⟩ := one_read r w
    · exact hn ⟨u,.inl h⟩
    exact hn ⟨u,.inr ⟨j,s hj,h⟩⟩
  obtain ⟨i,hi,di⟩ := over
  by_cases other : ∃ j ∈ S, i ≠ j ∧ d j ≠ 0
  · obtain ⟨j,hj,ne,dj⟩ := other
    exact ⟨b,d,i,j,hi,hj,ne,di,dj,nz⟩
  apply (hn (one_read e ?_)).elim
  have same {j} (hj : j ∈ S.filter fun t => d t ≠ 0) : i = j :=
    Classical.byContradiction fun ne => other ⟨j,(mem_filter.mp hj).1,ne,(mem_filter.mp hj).2⟩
  exact card_le_one.mpr fun _ u _ v => (same u).symm.trans (same v)

end Syndrome

end Mettapedia.Combinatorics.WitnessRigidity
