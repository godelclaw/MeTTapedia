import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceOrbitCost

/-!
# The unique multilinear representative of the Boolean restriction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
open Finset MvPolynomial
open scoped Classical

variable {V : Type*} {R : Type*} [CommRing R]

noncomputable section

variable {S T U : Set (MvPolynomial V R)} {f g : MvPolynomial V R} {n m k : ℕ}

variable [DecidableEq V] {t u : Finset V}

open SignedMarginal

variable [Fintype V] {F : Visible V}

open Equiv

variable {P : MvPolynomial (V × V) R} {A : Visible (V × V)}

def canonical (f : MvPolynomial V R) := reduce univ f

def Multi (f : MvPolynomial V R) := ∀ i, degreeOf i f ≤ 1

theorem term_univ (d : V →₀ ℕ) (a : R) :
    term univ d a = C a * ∏ i ∈ d.support, X i := by
  simp only [term,power,mem_univ,ite_true,pow_one]

theorem canonical_sum (f : MvPolynomial V R) :
    canonical f = ∑ s : Finset V, C (aggregate f s) * ∏ i ∈ s, X i := by
  have he : canonical f = ∑ d ∈ f.support, term univ d (coeff d f) := by
    conv => lhs; rw [as_sum f]
    simp only [canonical,map_sum,reduce_term]
  rw [he,← sum_fiberwise f.support (fun d => d.support)]
  apply sum_congr rfl
  intro s _
  rw [aggregate,map_sum,sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [term_univ,(mem_filter.mp hd).2]

theorem canonical_point (f : MvPolynomial V R) (u : Finset V) :
    eval (point R u) (canonical f) = eval (point R u) f := by
  rw [canonical_sum,map_sum,observed f u]
  have he : u.powerset = univ.filter (fun t => t ⊆ u) := by ext; simp
  rw [he,sum_filter]
  apply sum_congr rfl
  intro t _
  rw [map_mul,eval_C,map_prod]
  split
  · rename_i h
    rw [prod_eq_one (fun i hi => by rw [eval_X,point,ite_eq_left (h hi)]),mul_one]
  rename_i h
  obtain ⟨i,hi,hn⟩ := not_subset.mp h
  rw [prod_eq_zero hi (by rw [eval_X,point,ite_eq_right hn]),mul_zero]

theorem canonical_multi [Nontrivial R] (f : MvPolynomial V R) : Multi (canonical f) := by
  intro i
  rw [canonical_sum]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro s _
  apply (degreeOf_mul_le _ _ _).trans
  rw [degreeOf_C,zero_add]
  apply (degreeOf_prod_le _ _ _).trans
  simp only [degreeOf_X,sum_ite_eq]
  split <;> decide

theorem Multi.fix (h : Multi f) : canonical f = f := by
  rw [canonical,as_sum f,map_sum]
  apply sum_congr rfl
  intro d hd
  rw [reduce_term,term_univ,monomial_eq,Finsupp.prod]
  congr 1
  apply prod_congr rfl
  intro i hi
  have he : d i ≤ 1 := degreeOf_le_iff.mp (h i) d hd
  rw [show d i = 1 by have := Finsupp.mem_support_iff.mp hi; omega,pow_one]

omit [Fintype V] in
theorem aggregate_eq (h : ∀ s, eval (point R s) f = eval (point R s) g) (t : Finset V) :
    aggregate f t = aggregate g t := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    have he := h t
    have hh : t ∈ t.powerset := mem_powerset.mpr Subset.rfl
    rw [observed,observed,← sum_erase_add _ (aggregate f) hh,
      ← sum_erase_add _ (aggregate g) hh] at he
    have hx : ∑ s ∈ t.powerset.erase t, aggregate f s =
        ∑ s ∈ t.powerset.erase t, aggregate g s := by
      apply sum_congr rfl
      intro s hs
      obtain ⟨hn,hs⟩ := mem_erase.mp hs
      exact ih s (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs,hn⟩)
    rw [hx] at he
    exact add_left_cancel he

theorem canonical_eq (h : ∀ s, eval (point R s) f = eval (point R s) g) :
    canonical f = canonical g := by
  rw [canonical_sum,canonical_sum]
  simp only [aggregate_eq h]

theorem unique (hf : Multi f) (hg : Multi g)
    (h : ∀ s, eval (point R s) f = eval (point R s) g) : f = g := by
  rw [← hf.fix,← hg.fix,canonical_eq h]

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
