import Mettapedia.Combinatorics.WitnessRigidity.TernaryDifferences

/-!
# Alternating sums of tests on low-degree residues

Track the already required variables U. Each finite difference of the
test can require at most r additional variables. Any unused coordinate
cancels the constant part of the test.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace ExtensionCount

variable {ι : Type*} [DecidableEq ι] {D U B : Finset ι} {m : ℤ} {r t : ℕ}
  {v : F → ℤ}

def moment (D U : Finset ι) (p : Finset ι → F) (v : F → ℤ) :=
  ∑ z ∈ D.powerset, (-1:ℤ)^z.card * (if U ⊆ z then v (p z) else 0)

theorem constant_mod {p : Finset ι → F} (h : U.card < D.card)
    (a : ∀ x y, m ∣ v (p x) - v (p y)) : m ∣ moment D U p v := by
  obtain ⟨i,hi,hu⟩ := not_subset.mp (show ¬ D ⊆ U from fun e => h.not_ge (card_le_card e))
  unfold moment
  conv_rhs => arg 1; rw [← insert_erase hi]
  rw [sum_powerset_insert (notMem_erase i D),← sum_add_distrib]
  apply Finset.dvd_sum
  intro z hz
  have n := (subset_erase.mp (mem_powerset.mp hz)).2
  have sub : U ⊆ insert i z ↔ U ⊆ z := by
    refine ⟨fun le u h => (mem_insert.mp (le h)).resolve_left ?_, fun e => e.trans (subset_insert ..)⟩
    exact fun e => hu (e ▸ h)
  simp only [sub,card_insert_of_notMem n,pow_succ]
  by_cases e : U ⊆ z
  · rw [ite_eq_left e,ite_eq_left e,mul_neg_one,neg_mul,← sub_eq_add_neg,← mul_sub]
    exact dvd_mul_of_dvd_right (a _ _) _
  simp [e]

def evaluate (B : Finset ι) (s : Finset (Finset ι)) (c : Finset ι → F) (x : Finset ι) :=
  ∑ T ∈ s, c T * monomial F T (B ∪ x)

theorem moment_step {s : Finset (Finset ι)} {T : Finset ι} (h : T ∉ s)
    (c : Finset ι → F) :
    moment D U (evaluate B (insert T s) c) v =
    moment D U (evaluate B s c) v + moment D (U ∪ (T \ B)) (evaluate B s c) (diff (c T) v) := by
  unfold moment
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  have sub : T \ B ⊆ z ↔ T ⊆ B ∪ z := by
    constructor
    · intro e i hi
      by_cases a : i ∈ B
      · exact mem_union_left _ a
      exact mem_union_right _ (e (mem_sdiff.mpr ⟨hi,a⟩))
    exact fun e _ hi => (mem_union.mp (e (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
  have eq : evaluate B (insert T s) c z = evaluate B s c z + c T * monomial F T (B ∪ z) :=
    by simp [evaluate,sum_insert h,add_comm]
  simp only [eq,union_subset_iff,sub,monomial]
  by_cases a : U ⊆ z <;> by_cases b : T ⊆ B ∪ z <;> simp [a,b,diff]
  ring

theorem moment_dvd (B : Finset ι) (s : Finset (Finset ι)) (c : Finset ι → F)
    (small : ∀ T ∈ s, T.card ≤ r) (smooth : Smooth m t v)
    (gap : U.card + t*r < D.card) : m ∣ moment D U (evaluate B s c) v := by
  induction s using Finset.induction_on generalizing t v U with
  | empty => exact constant_mod (by omega) (by intro x y; simp [evaluate])
  | @insert T s h ih =>
    cases t with
    | zero =>
      apply constant_mod (by omega)
      intro x y
      simpa [diff] using (show ∀ a z, m ∣ diff a v z from smooth) (evaluate B (insert T s) c x - evaluate B (insert T s) c y)
        (evaluate B (insert T s) c y)
    | succ t =>
      rw [moment_step h]
      have sub (A) (ha : A ∈ s) := small A (mem_insert_of_mem ha)
      apply dvd_add (ih sub smooth gap)
      apply ih sub ((show ∀ a, Smooth m t (diff a v) from smooth) (c T))
      have c₁ := card_union_le U (T \ B)
      have c₂ := card_le_card (sdiff_subset (s := T) (t := B))
      have c₃ := small T (mem_insert_self ..)
      rw [Nat.succ_mul] at gap
      omega


variable [Fintype ι]

theorem evaluate_exists {p : Finset ι → F} (h : DegreeLE p r) (B : Finset ι) :
    ∃ (s : Finset (Finset ι)) (c : Finset ι → F),
      (∀ T ∈ s, T.card ≤ r) ∧ evaluate B s c = fun x => p (B ∪ x) := by
  let c (T : Finset ι) := (-1:F)^T.card * face (twist p) (univ \ T) ∅
  refine ⟨univ.powerset.filter (fun T => T.card ≤ r),c,
    fun T u => (mem_filter.mp u).2,?_⟩
  funext x
  have e : projected (twist p) univ (B ∪ x) = p (B ∪ x) := by
    simp only [projected,inter_univ,signed,face_univ,twist,← mul_assoc,← mul_pow,
      neg_mul_neg,one_mul,one_pow]
  rw [← e,projected_expansion,evaluate,sum_filter]
  apply sum_congr rfl
  intro T ht
  by_cases a : T.card ≤ r
  · rw [ite_eq_left a]
  have n := card_le_univ T
  have z := (degree_iff.mp h) (univ \ T) (by
    rw [card_sdiff_of_subset (subset_univ T),card_univ]
    omega)
  rw [ite_eq_right a,z,mul_zero,zero_mul]

/-- Every integer-valued test of a degree-r ternary polynomial has
multilinear degree at most 2jr modulo 3^j, even after fixing inputs. -/
theorem residue_dvd {p : Finset ι → F} (hp : DegreeLE p r) (B : Finset ι)
    (j : ℕ) (v : F → ℤ) (gap : 2*j*r < D.card) :
    (3:ℤ)^j ∣ ∑ x ∈ D.powerset, (-1:ℤ)^x.card * v (p (B ∪ x)) := by
  obtain ⟨s,c,h,e⟩ := evaluate_exists hp B
  simpa only [e,moment,empty_subset,ite_true] using
    (moment_dvd (U := ∅) (D := D) B s c h (cyclic j v) (by simpa using gap))

end ExtensionCount

end Mettapedia.Combinatorics.WitnessRigidity
