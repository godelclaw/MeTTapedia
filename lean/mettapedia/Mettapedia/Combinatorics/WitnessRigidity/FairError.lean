import Mettapedia.Combinatorics.WitnessRigidity.FairTest

/-!
# A fair-coin obstruction with a degree bound

At a minimal conflicting face, in a shared direction each function changes
on exactly one edge. The two edges determine both the error in the means
and the highest multilinear coefficient, in any characteristic.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace ExtensionCount

variable {ι : Type*} [DecidableEq ι] {q k : Finset ι → ℕ}
  {B D Y x y : Finset ι} {i j : ι}

structure OneEdge (B D : Finset ι) (q : Finset ι → ℕ) (i : ι) (x : Finset ι) : Prop where
  free : i ∈ D
  edge : Changes B D q i x
  only : ∀ {z}, Changes B D q i z → z = x

def delta (B : Finset ι) (q : Finset ι → ℕ) (i : ι) (x : Finset ι) : ℤ :=
  (q (B ∪ x) : ℤ) - q (B ∪ insert i x)

theorem OneEdge.nonzero (a : OneEdge B D q i x) : delta B q i x ≠ 0 := by
  exact sub_ne_zero.mpr (Int.ofNat_injective.ne a.edge.2.2)

theorem OneEdge.agree (a : OneEdge B D q i x) {z : Finset ι}
    (hz : z ∈ (D.erase i).powerset) (ne : z ≠ x) :
    q (B ∪ z) = q (B ∪ insert i z) := by
  obtain ⟨sub,n⟩ := subset_erase.mp (mem_powerset.mp hz)
  exact of_not_not fun h => ne (a.only ⟨sub,n,h⟩)

theorem OneEdge.sum_eq (a : OneEdge B D q i x) :
    total B (D.erase i) q - total (insert i B) (D.erase i) q = delta B q i x := by
  unfold total delta
  rw [← sum_sub_distrib,sum_eq_single_of_mem x (mem_powerset.mpr (subset_erase.mpr
    ⟨a.edge.1,a.edge.2.1⟩))]
  · rw [insert_union,union_insert]
  intro z hz ne
  simp [a.agree hz ne,insert_union,union_insert]

theorem Minimal.error_eq (h : Minimal B D q k) (a : OneEdge B D q i x)
    (b : OneEdge B D k i y) : error B D q k = delta B q i x * delta B k i y := by
  obtain ⟨u,v⟩ := h i a.free
  have e := error_split (notMem_erase i D) (zero u) (zero v)
  rw [insert_erase a.free,a.sum_eq,b.sum_eq] at e
  exact e

theorem Minimal.witness (h : Minimal B D q k) (c : Conflict B D q k) :
    ∃ i x y, OneEdge B D q i x ∧ OneEdge B D k i y := by
  obtain ⟨i,hi,x,y,a,b⟩ := c
  exact ⟨i,x,y,⟨hi,a,h.unique hi a b⟩,⟨hi,b,h.swap.unique hi b a⟩⟩

theorem Minimal.nonzero (h : Minimal B D q k) (c : Conflict B D q k) :
    error B D q k ≠ 0 := by
  obtain ⟨i,x,y,a,b⟩ := h.witness c
  rw [h.error_eq a b]
  exact mul_ne_zero a.nonzero b.nonzero

theorem OneEdge.coeff {K : Type*} [CommRing K] (a : OneEdge B D k i y)
    (p : Finset ι → K) (e : ∀ z ⊆ D, p z = (k (B ∪ z) : K)) :
    ∑ z ∈ D.powerset, (-1:K)^z.card * p z = (-1:K)^y.card * (delta B k i y : K) := by
  conv_lhs => arg 1; rw [← insert_erase a.free]
  rw [sum_powerset_insert (notMem_erase i D), ← sum_add_distrib]
  have mt (z) (hz : z ∈ (D.erase i).powerset) :
      (-1:K)^z.card * p z + (-1:K)^(insert i z).card * p (insert i z) =
        (-1:K)^z.card * (delta B k i z : K) := by
    obtain ⟨sub,n⟩ := subset_erase.mp (mem_powerset.mp hz)
    rw [card_insert_of_notMem n,pow_succ,e _ sub,e _ (insert_subset_iff.mpr ⟨a.free,sub⟩)]
    unfold delta
    push_cast
    ring
  rw [sum_congr rfl mt, sum_eq_single_of_mem y (mem_powerset.mpr
      (subset_erase.mpr ⟨a.edge.1,a.edge.2.1⟩))]
  intro z hz ne
  simp [delta,a.agree hz ne]

theorem OneEdge.degree {K : Type*} [Field K] {p : Finset ι → K} {d : ℕ}
    (a : OneEdge B D k i y) (hd : DegreeLE p d) (e : ∀ z ⊆ D, p z = (k (B ∪ z) : K))
    (nz : (delta B k i y : K) ≠ 0) : D.card ≤ d := by
  by_contra! h
  exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) nz)
    ((a.coeff p e).symm.trans (hd D h))


theorem Conflict.enlarge (h : Conflict B D q k) (s : B ∪ D ⊆ Y)
    (dis : Disjoint B D) : Conflict ∅ Y q k := by
  obtain ⟨i,hi,x,y,a,b⟩ := h
  have lift {f : Finset ι → ℕ} {u} (c : Changes B D f i u) :
      Changes ∅ Y f i (B ∪ u) := by
    refine ⟨(union_subset_union (Subset.refl B) c.1).trans s,
      by simp [disjoint_right.mp dis hi,c.2.1],?_⟩
    simpa [union_insert] using c.2.2
  exact ⟨i,s (mem_union_right _ hi),_,_,lift a,lift b⟩

theorem fair_iff :
    Conflict ∅ Y q k ↔ ∃ B D, B ∪ D ⊆ Y ∧ Disjoint B D ∧ error B D q k ≠ 0 := by
  constructor
  · intro c
    obtain ⟨B,D,sub,dis,h,t⟩ := c.minimal (Y := Y) (by simp) (by simp)
    exact ⟨B,D,sub,dis,t.nonzero h⟩
  rintro ⟨B,D,sub,dis,h⟩
  exact Conflict.enlarge (of_not_not fun n => h (zero n)) sub dis

end ExtensionCount

end Mettapedia.Combinatorics.WitnessRigidity
