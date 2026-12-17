import Mettapedia.Combinatorics.WitnessRigidity.DenseSigns

/-!
# A sharp density threshold for binary interpolation

Above density eleven sixteenths an affine reading that is Boolean
on the support is already binary affine there. A projection along one
active direction lets the interpolation cross every missing vertex.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace SignCode

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {g h : Finset ι → K} {v : Live g → B} {i j : ι} {x : Finset ι}

def valid (h : Finset ι → K) (x : Finset ι) : Prop := h x = 0 ∨ h x = 1

instance (h : Finset ι → K) (x : Finset ι) : Decidable (valid h x) :=
  inferInstanceAs (Decidable (_ = (0:K) ∨ _ = (1:K)))

def errors (h : Finset ι → K) (x : Finset ι) : ℕ := if valid h x then 0 else 1

omit [Fintype ι] [DecidableEq K] in
private theorem opposite (l : LinearForm h) (a : slope h i ≠ 0) (n : i ∉ x)
    (u : valid h x) (t : valid h (insert i x)) :
    h (insert i x) = 1 - h x := by
  have e : h (insert i x) ≠ h x := by rw [l.step n]; simpa
  rcases u with e₁|e₁ <;> rcases t with e₂|e₂ <;> simp_all

omit [Fintype ι] in
private theorem one_error (l : LinearForm h) (odd : (2:K) ≠ 0)
    (a : slope h i ≠ 0) (b : slope h j ≠ 0)
    (ne : i ≠ j) (n : i ∉ x) (m : j ∉ x) :
    1 ≤ errors h x + errors h (insert i x) +
      (errors h (insert j x) + errors h (insert i (insert j x))) := by
  by_contra! e
  have all : valid h x ∧ valid h (insert i x) ∧ valid h (insert j x) ∧
      valid h (insert i (insert j x)) := by
    unfold errors at e
    split_ifs at e <;> first | omega | exact ⟨by assumption,by assumption,by assumption,by assumption⟩
  obtain ⟨r,s,t,u⟩ := all
  have k := opposite l a n r s
  have w := opposite l b m r t
  have z := opposite l a (show i ∉ insert j x by simp [ne,n]) t u
  rw [l.step n] at k
  rw [l.step (show i ∉ insert j x by simp [ne,n])] at z
  apply a
  apply (mul_eq_zero.mp (show 2 * slope h i = 0 by linear_combination k + z - 2*w)).resolve_left odd

private theorem errors_le (l : LinearForm h)
    (small : 16 * (∑ x, errors h x) < 5 * 2^Fintype.card ι) :
    4 * (∑ x, errors h x) ≤ 2^Fintype.card ι := by
  have b := (l.cost.mul (l.sub (LinearForm.const 1)).cost).degree.gap
  have eq : weight (fun x => h x * (h x - 1)) = ∑ x, errors h x := by
    rw [weight,card_filter]
    apply sum_congr rfl
    intro x _
    simp [errors,valid,sub_eq_zero]
    split_ifs <;> grind
  rw [eq] at b
  omega

/-- On every two-dimensional face in active directions exactly
one value fails. The support gap rules out a few exceptional faces. -/
theorem square_exact (l : LinearForm h) (odd : (2:K) ≠ 0)
    (small : 16 * (∑ x, errors h x) < 5 * 2^Fintype.card ι)
    (a : slope h i ≠ 0) (b : slope h j ≠ 0)
    (ne : i ≠ j) (n : i ∉ x) (m : j ∉ x) :
    1 = errors h x + errors h (insert i x) +
      (errors h (insert j x) + errors h (insert i (insert j x))) := by
  let T := (univ.erase i).erase j
  let f (z : Finset ι) := errors h z + errors h (insert i z)
  have low (z) (u : z ∈ T.powerset) : 1 ≤ f z + f (insert j z) := by
    obtain ⟨e,w⟩ := subset_erase.mp (mem_powerset.mp u)
    exact one_error l odd a b ne (subset_erase.mp e).2 w
  have ht : x ∈ T.powerset := mem_powerset.mpr
    (subset_erase.mpr ⟨subset_erase.mpr ⟨subset_univ _,n⟩,m⟩)
  apply (sum_eq_sum_iff_of_le low).mp _ x ht
  apply le_antisymm (sum_le_sum low)
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have c : T.card + 1 + 1 = Fintype.card ι := by
    simp only [T,card_erase_add_one hj,card_erase_add_one (mem_univ i),card_univ]
  rw [sum_const_nat (m := 1) (fun _ _ => rfl),mul_one,card_powerset,
    sum_add_distrib,← sum_powerset_insert (show j ∉ T from notMem_erase j _)]
  unfold T f
  rw [insert_erase hj,sum_add_distrib,← sum_powerset_insert (notMem_erase i univ),
    insert_erase (mem_univ _),powerset_univ]
  have z := errors_le l small
  rw [← c,pow_succ,pow_succ] at z
  unfold T at z
  omega

private def residualBit (h : Finset ι → K) (x : Finset ι) :=
  indexBit (h x) - ∑ j ∈ x, indexBit (slope h j)

private def intercept (h : Finset ι → K) (i : ι) (x : Finset ι) :=
  if valid h x then residualBit h x else residualBit h (insert i x)

omit [Fintype ι] in
private theorem same_intercept (l : LinearForm h) (n : j ∉ x)
    (e : valid h x ∧ valid h (insert j x) ∨ slope h j = 0) :
    residualBit h (insert j x) = residualBit h x := by
  unfold residualBit
  rw [sum_insert n]
  rcases e with ⟨r,s⟩|u
  · rw [slope_binary l n r s]
    ring
  simp [l.step n,u,indexBit]

omit [Fintype ι] in
private theorem upper (l : LinearForm h) (n : i ∉ x) (t : valid h (insert i x)) :
    intercept h i x = residualBit h (insert i x) := by
  unfold intercept
  split
  · rename_i r
    exact (same_intercept l n (.inl ⟨r,t⟩)).symm
  rfl

private theorem along (l : LinearForm h) (odd : (2:K) ≠ 0)
    (small : 16 * (∑ x, errors h x) < 5 * 2^Fintype.card ι)
    (a : slope h i ≠ 0) (n : i ∉ x) :
    intercept h i x = intercept h i ∅ := by
  induction x using Finset.induction_on with
  | empty => rfl
  | @insert j x m ih =>
    obtain ⟨ne,u⟩ : i ≠ j ∧ i ∉ x := by simpa using n
    rw [← ih u]
    have w : j ∉ insert i x := by simp [m,ne.symm]
    by_cases b : slope h j = 0
    · have eq : valid h (insert j x) ↔ valid h x := by simp [valid,l.step m,b]
      unfold intercept
      rw [if_congr eq (same_intercept l m (.inr b)) (by
        rw [insert_comm, same_intercept l w (.inr b)])]
    have e := square_exact l odd small a b ne u m
    have d : (valid h x ∧ valid h (insert j x)) ∨
        (valid h (insert i x) ∧ valid h (insert i (insert j x))) := by
      unfold errors at e
      split_ifs at e <;> first | omega | exact .inl ⟨by assumption,by assumption⟩ |
        exact .inr ⟨by assumption,by assumption⟩
    rcases d with ⟨r,s⟩|⟨r,s⟩
    · rw [intercept,intercept,ite_eq_left r,ite_eq_left s]
      exact same_intercept l m (.inl ⟨r,s⟩)
    rw [upper l n s,upper l u r,insert_comm]
    rw [insert_comm] at s
    exact same_intercept l w (.inl ⟨r,s⟩)

/-- The slopes in the binary interpolant are simply the indicators
of the nonzero field slopes. -/
theorem interpolate (l : LinearForm h) (odd : (2:K) ≠ 0)
    (small : 16 * (∑ x, errors h x) < 5 * 2^Fintype.card ι) :
    ∃ c : B, ∀ x, valid h x → indexBit (h x) = c + ∑ j ∈ x, indexBit (slope h j) := by
  by_cases a : ∃ i, slope h i ≠ 0
  · obtain ⟨i,hi⟩ := a
    refine ⟨intercept h i ∅,?_⟩
    intro x r
    apply sub_eq_iff_eq_add.mp
    change residualBit h x = _
    by_cases e : i ∈ x
    · have n := notMem_erase i x
      rw [← along l odd small hi n,upper l n (by rwa [insert_erase e]),insert_erase e]
    rw [← along l odd small hi e,intercept,ite_eq_left r]
  push Not at a
  exact ⟨indexBit (h ∅),fun x _ => by rw [l.expand x]; simp [a,indexBit]⟩

theorem dense_binary (odd : (2:K) ≠ 0)
    (d : 11 * 2^Fintype.card ι < 16 * weight g) (e : v ∈ library g) : Binary v := by
  obtain ⟨h,l,t⟩ := e
  have r (x : Live g) : valid h x := by rw [valid,t]; unfold liftBit; split <;> simp
  have m : (∑ x, errors h x) + weight g ≤ 2^Fintype.card ι := by
    rw [weight,card_filter,← sum_add_distrib,← Fintype.card_finset]
    change _ ≤ (univ : Finset (Finset ι)).card
    rw [← mul_one (univ : Finset (Finset ι)).card,← sum_const_nat (m := 1) (fun _ _ => rfl)]
    apply sum_le_sum
    intro x _
    by_cases u : g x = 0
    · simp [u,errors]
      split <;> simp
    have y : valid h x := r ⟨x,u⟩
    simp [errors,y,u]
  obtain ⟨c,w⟩ := interpolate l odd (by omega)
  refine ⟨c,fun i => indexBit (slope h i),?_⟩
  intro x
  rw [← w x (r x),t]
  rcases bit_cases (v x) with a|a <;> simp [a,indexBit,liftBit]

/-- At density strictly above 11/16, binary interpolation alone
decides realizability. No connectivity test is required. -/
theorem dense_iff (odd : (2:K) ≠ 0) (d : 11 * 2^Fintype.card ι < 16 * weight g) :
    Checks (library g) v ↔ Binary v := by
  rw [checks_iff]
  exact ⟨span_binary_of (fun _ => dense_binary odd d),binary_mem⟩

/-- Weight modulo three on four bits, with a sign at weights 1, 2 and 4. -/
def threshold (x : Finset (Fin 4)) : F := x.card

theorem sharp_density :
    16 * weight threshold = 11 * 2^Fintype.card (Fin 4) ∧
    Checks (library threshold) (target threshold) ∧ ¬ Binary (target threshold) := by
  refine ⟨by decide,passes (Submodule.subset_span ?_),?_⟩
  · refine ⟨fun x => threshold x - 1,?_,?_⟩
    · exact ⟨-1,fun _ => 1,by simp [threshold,sub_eq_add_neg,add_comm]⟩
    intro x
    exact (show ∀ z : F, z ≠ 0 → z - 1 = liftBit F (if z = 1 then 0 else 1)
      by decide) _ x.property
  rintro ⟨a,b,t⟩
  have e := t ⟨{0,1,2,3},by decide⟩
  have f := t ⟨{0,1},by decide⟩
  have u := t ⟨{2},by decide⟩
  have w := t ⟨{3},by decide⟩
  clear t
  have n : (0 : Fin 4) ∉ ({1,2,3} : Finset (Fin 4)) := by decide
  have m : (1 : Fin 4) ∉ ({2,3} : Finset (Fin 4)) := by decide
  have p : (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
  norm_num [target,threshold,Finset.sum_insert,n,m,p] at e f u w
  revert e f u w
  generalize b 0 = i, b 1 = j, b 2 = k, b 3 = r
  revert a i j k r
  decide

end SignCode

end Mettapedia.Combinatorics.WitnessRigidity
