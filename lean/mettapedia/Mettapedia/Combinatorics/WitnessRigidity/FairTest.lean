import Mettapedia.Combinatorics.WitnessRigidity.Projected

/-!
# Counting extensions on a face

On a Boolean face the error in replacing one vote per world by one vote
per extension is an integer determinant divided by the product of the
two total masses. Disjoint coordinate dependencies force it to vanish.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace ExtensionCount

variable {ι : Type*} [DecidableEq ι] {q k : Finset ι → ℕ}
  {B D Y x y : Finset ι} {i j : ι}

def total (B D : Finset ι) (q : Finset ι → ℕ) : ℤ :=
  ∑ x ∈ D.powerset, (q (B ∪ x) : ℤ)

/-- Cross multiplication compares the two averages without division. -/
def error (B D : Finset ι) (q k : Finset ι → ℕ) : ℤ :=
  2 ^ D.card * total B D (q*k) - total B D q * total B D k

def Changes (B D : Finset ι) (q : Finset ι → ℕ) (i : ι) (x : Finset ι) : Prop :=
  x ⊆ D ∧ i ∉ x ∧ q (B ∪ x) ≠ q (B ∪ insert i x)

def Conflict (B D : Finset ι) (q k : Finset ι → ℕ) : Prop :=
  ∃ i ∈ D, ∃ x y, Changes B D q i x ∧ Changes B D k i y

theorem total_split (hi : i ∉ D) :
    total B (insert i D) q = total B D q + total (insert i B) D q := by
  simp [total, sum_powerset_insert hi, union_insert, insert_union]

theorem Changes.low (h : Changes B D q i x) (j : ι) :
    Changes B (insert j D) q i x :=
  ⟨h.1.trans (subset_insert ..), h.2⟩

theorem Changes.high (h : Changes (insert j B) D q i x) (ne : i ≠ j) :
    Changes B (insert j D) q i (insert j x) := by
  refine ⟨insert_subset_insert j h.1, by simp [ne,h.2.1], ?_⟩
  simpa only [insert_union, union_insert, insert_comm i j] using h.2.2

theorem Conflict.low (h : Conflict B D q k) (j : ι) :
    Conflict B (insert j D) q k := by
  obtain ⟨i,hi,x,y,a,b⟩ := h
  exact ⟨i,mem_insert_of_mem hi,x,y,a.low j,b.low j⟩

theorem Conflict.high (h : Conflict (insert j B) D q k) (hj : j ∉ D) :
    Conflict B (insert j D) q k := by
  obtain ⟨i,hi,x,y,a,b⟩ := h
  have ne : i ≠ j := by rintro rfl; contradiction
  exact ⟨i,mem_insert_of_mem hi,_,_,a.high ne,b.high ne⟩

theorem total_same (hi : i ∉ D) (h : ¬∃ x, Changes B (insert i D) q i x) :
    total B D q = total (insert i B) D q := by
  apply sum_congr rfl
  intro x hx
  have hx := mem_powerset.mp hx
  have e : q (B ∪ x) = q (B ∪ insert i x) := by
    by_contra n
    exact h ⟨x,hx.trans (subset_insert ..),notMem_mono hx hi,n⟩
  simp [e,union_insert,insert_union]

theorem error_split (hi : i ∉ D) (u : error B D q k = 0)
    (v : error (insert i B) D q k = 0) :
    error B (insert i D) q k = (total B D q - total (insert i B) D q) *
      (total B D k - total (insert i B) D k) := by
  unfold error at *
  rw [card_insert_of_notMem hi,pow_succ,total_split hi,total_split hi,total_split hi]
  linear_combination 2*u + 2*v

theorem zero (h : ¬Conflict B D q k) : error B D q k = 0 := by
  induction D using Finset.induction_on generalizing B with
  | empty => simp [error,total]
  | @insert i D hi ih =>
    rw [error_split hi (ih (fun c => h (c.low i))) (ih (fun c => h (c.high hi)))]
    by_cases t : ∃ x, Changes B (insert i D) q i x
    · obtain ⟨x,a⟩ := t
      have n : ¬∃ y, Changes B (insert i D) k i y :=
        fun ⟨y,b⟩ => h ⟨i,mem_insert_self ..,x,y,a,b⟩
      rw [total_same hi n,sub_self,mul_zero]
    rw [total_same hi t,sub_self,zero_mul]


/-- Every further pin removes all shared dependencies. -/
def Minimal (B D : Finset ι) (q k : Finset ι → ℕ) : Prop :=
  ∀ j ∈ D, ¬Conflict B (D.erase j) q k ∧ ¬Conflict (insert j B) (D.erase j) q k

theorem Minimal.swap (h : Minimal B D q k) : Minimal B D k q := by
  intro j hj
  obtain ⟨a,b⟩ := h j hj
  constructor
  · rintro ⟨i,hi,x,y,u,v⟩
    exact a ⟨i,hi,y,x,v,u⟩
  rintro ⟨i,hi,x,y,u,v⟩
  exact b ⟨i,hi,y,x,v,u⟩

theorem Changes.down (h : Changes B D q i x) (hj : j ∉ x) :
    Changes B (D.erase j) q i x := ⟨subset_erase.mpr ⟨h.1,hj⟩,h.2⟩

theorem Changes.up (h : Changes B D q i x) (hj : j ∈ x) :
    Changes (insert j B) (D.erase j) q i (x.erase j) := by
  refine ⟨erase_subset_erase _ h.1,notMem_mono (erase_subset ..) h.2.1,?_⟩
  rw [insert_union,← union_insert,insert_erase hj,insert_union,← union_insert,
      insert_comm j i,insert_erase hj]
  exact h.2.2

theorem Minimal.opposite (h : Minimal B D q k) (hi : i ∈ D)
    (a : Changes B D q i x) (b : Changes B D k i y)
    (hj : j ∈ D) (hne : i ≠ j) : j ∈ x ↔ j ∉ y := by
  have e : i ∈ D.erase j := mem_erase.mpr ⟨hne,hi⟩
  constructor
  · exact fun u v => (h j hj).2 ⟨i,e,_,_,a.up u,b.up v⟩
  intro v
  by_contra u
  exact (h j hj).1 ⟨i,e,x,y,a.down u,b.down v⟩

theorem Minimal.unique (h : Minimal B D q k) (hi : i ∈ D)
    (a : Changes B D q i x) (b : Changes B D k i y)
    {z : Finset ι} (c : Changes B D q i z) : z = x := by
  ext j
  by_cases e : j ∈ D
  · by_cases ne : i = j
    · subst j
      simp [a.2.1,c.2.1]
    rw [h.opposite hi c b e ne,h.opposite hi a b e ne]
  simp [notMem_mono c.1 e,notMem_mono a.1 e]

/-- Search for a minimal obstruction among the faces contained in Y. -/
theorem Conflict.minimal (h : Conflict B D q k) (hy : B ∪ D ⊆ Y)
    (hd : Disjoint B D) :
    ∃ A S, A ∪ S ⊆ Y ∧ Disjoint A S ∧ Conflict A S q k ∧ Minimal A S q k := by
  induction D using Finset.strongInductionOn generalizing B with
  | _ D ih =>
    by_cases t : Minimal B D q k
    · exact ⟨B,D,hy,hd,h,t⟩
    unfold Minimal at t
    push Not at t
    obtain ⟨j,hj,b⟩ := t
    obtain ⟨hb,he⟩ := union_subset_iff.mp hy
    by_cases c : Conflict B (D.erase j) q k
    · exact ih _ (erase_ssubset hj) c (union_subset hb ((erase_subset ..).trans he))
        (hd.mono_right (erase_subset ..))
    exact ih _ (erase_ssubset hj) (b c)
      (union_subset (insert_subset_iff.mpr ⟨he hj,hb⟩) ((erase_subset ..).trans he))
      (disjoint_insert_left.mpr ⟨notMem_erase j D,hd.mono_right (erase_subset ..)⟩)

end ExtensionCount

end Mettapedia.Combinatorics.WitnessRigidity
