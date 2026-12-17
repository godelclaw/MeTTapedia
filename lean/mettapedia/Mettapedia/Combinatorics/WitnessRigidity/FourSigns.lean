import Mettapedia.Combinatorics.WitnessRigidity.DenseReadings

/-!
# Four witnesses suffice to certify a sign obstruction

On a set of density greater than two thirds, binary affine interpolation
is equivalent to preserving sums on parallelograms. Above eleven sixteenths
this also decides realizability by any affine indicator encoding.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace SignCode

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K]
  {g h : Finset ι → K} {v : Live g → B} {i j : ι} {x : Finset ι}

open scoped symmDiff

/-- The value of a binary difference depends only on the displacement. -/
def Four (v : Live g → B) : Prop :=
  ∀ x y s t : Live g, x.val ∆ y.val = s.val ∆ t.val → v x + v y = v s + v t

private theorem double (b : B) : b + b = 0 := by revert b; decide

omit [DecidableEq K] [Fintype ι] in
theorem binary_sum (b : ι → B) (x y : Finset ι) :
    (∑ i ∈ x ∆ y, b i) = (∑ i ∈ x, b i) + ∑ i ∈ y, b i := by
  let U := x ∪ y
  have e (z : Finset ι) (h : z ⊆ U) :
      ∑ i ∈ z, b i = ∑ i ∈ U, if i ∈ z then b i else 0 := by
    rw [sum_ite_mem U z b,inter_eq_right.mpr h]
  rw [e (x ∆ y) symmDiff_subset_union,e x subset_union_left,e y subset_union_right,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases a : i ∈ x <;> by_cases c : i ∈ y <;> simp [mem_symmDiff,a,c,double]

omit [DecidableEq K] [Fintype ι] in
theorem Binary.four (e : Binary v) : Four v := by
  obtain ⟨a,b,t⟩ := e
  have q (x y : Live g) : v x + v y = ∑ i ∈ x.val ∆ y.val, b i := by
    rw [t,t,binary_sum,add_add_add_comm,double,zero_add]
  intro x y s u h
  rw [q,q,h]

/-- At density above two thirds any two directions can be walked
consecutively while staying on the support. -/
theorem triangle (d : 2 * 2^Fintype.card ι < 3 * weight g) (a b : Finset ι) :
    ∃ x y z : Live g, x.val ∆ y.val = a ∧ y.val ∆ z.val = b := by
  let f (x : Finset ι) : ℕ := if g x ≠ 0 then 1 else 0
  have eq (s : Finset ι) : ∑ x, f (x ∆ s) = weight g := by
    rw [weight,card_filter]
    exact Fintype.sum_equiv (Equiv.ofBijective _ (Function.Involutive.bijective
      (f := fun x => x ∆ s) (fun _ => symmDiff_symmDiff_cancel_right _ _))) _ _ (fun _ => rfl)
  by_contra h
  have bd (x : Finset ι) (_ : x ∈ univ) : f (x ∆ a) + f x + f (x ∆ b) ≤ 2 := by
    unfold f
    split_ifs with ha hx hb <;> try decide
    exact (h ⟨⟨_,ha⟩,⟨_,hx⟩,⟨_,hb⟩,by
      change x ∆ a ∆ x = a
      rw [symmDiff_comm x a,symmDiff_symmDiff_cancel_right],
      symmDiff_symmDiff_cancel_left _ _⟩).elim
  have w : ∑ x, f x = weight g := by rw [weight,card_filter]
  have s := sum_le_sum bd
  rw [sum_add_distrib,sum_add_distrib,eq,eq,w,sum_const_nat (m := 2) (fun _ _ => rfl),
    card_univ,Fintype.card_finset] at s
  omega

theorem Four.binary (e : Four v) (d : 2 * 2^Fintype.card ι < 3 * weight g) : Binary v := by
  have one (i : ι) : ∃ c : B, ∀ x y : Live g, x.val ∆ y.val = {i} → v x + v y = c := by
    obtain ⟨s,t,_,p,_⟩ := triangle d {i} ∅
    exact ⟨v s + v t,fun x y h => e _ _ _ _ (h.trans p.symm)⟩
  choose b hb using one
  have all (D : Finset ι) (x y : Live g) (h : x.val ∆ y.val = D) :
      v x + v y = ∑ i ∈ D, b i := by
    induction D using Finset.induction_on generalizing x y with
    | empty =>
      have u : x.val = y.val := by
        ext i
        have r := congrArg (fun z : Finset ι => i ∈ z) h
        simp only [mem_symmDiff,notMem_empty,eq_iff_iff] at r
        tauto
      rw [Subtype.ext u,double,sum_empty]
    | @insert i z n ih =>
      obtain ⟨s,t,u,p,q⟩ := triangle d {i} z
      have m : s.val ∆ u.val = insert i z := by
        calc
          _ = s.val ∆ t.val ∆ (t.val ∆ u.val) := by
            rw [symmDiff_assoc,symmDiff_symmDiff_cancel_left]
          _ = _ := by
            rw [p,q]
            ext j
            by_cases a : j = i <;> simp [mem_symmDiff,a,n]
      rw [e x y s u (h.trans m.symm),sum_insert n,← hb i s t p,← ih t u q,
        add_assoc,← add_assoc (v t),double,zero_add]
  obtain ⟨x,_,_,_,_⟩ := triangle d ∅ ∅
  refine ⟨v x + ∑ i ∈ x.val, b i,b,?_⟩
  intro y
  rw [add_assoc,← binary_sum,← all _ x y rfl,← add_assoc,double,zero_add]

/-- A failed sign test has a certificate on four witnesses, regardless
of the number of affine readings or the dimension. -/
theorem four_iff (odd : (2:K) ≠ 0) (d : 11 * 2^Fintype.card ι < 16 * weight g) :
    Checks (library g) v ↔ Four v :=
  (dense_iff odd d).trans ⟨Binary.four,fun e => e.binary (by omega)⟩

end SignCode

end Mettapedia.Combinatorics.WitnessRigidity
