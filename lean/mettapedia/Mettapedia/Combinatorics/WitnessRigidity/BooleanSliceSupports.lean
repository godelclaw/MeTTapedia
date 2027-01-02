import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceMasks

/-!
# The coefficients seen by a sparse Boolean observer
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

def point (R : Type*) [CommRing R] (s : Finset V) (i : V) : R := if i ∈ s then 1 else 0

def aggregate (f : MvPolynomial V R) (s : Finset V) :=
  ∑ d ∈ f.support with d.support = s, f.coeff d

omit [Fintype V] in
theorem evaluate (d : V →₀ ℕ) (a : R) (s : Finset V) :
    eval (point R s) (monomial d a) = if d.support ⊆ s then a else 0 := by
  rw [monomial_eq,Finsupp.prod,map_mul,map_prod,eval_C]
  split
  · rename_i h
    rw [prod_eq_one (fun i hi => by rw [map_pow,eval_X,point,ite_eq_left (h hi),one_pow]),
      mul_one]
  rename_i h
  obtain ⟨i,hi,hn⟩ := not_subset.mp h
  rw [prod_eq_zero hi (by rw [map_pow,eval_X,point,ite_eq_right hn,
    zero_pow (Finsupp.mem_support_iff.mp hi)]),mul_zero]

omit [Fintype V] in
theorem observed (f : MvPolynomial V R) (t : Finset V) :
    eval (point R t) f = ∑ s ∈ t.powerset, aggregate f s := by
  have he : eval (point R t) f = ∑ d ∈ f.support with d.support ⊆ t, f.coeff d := by
    conv => lhs; rw [as_sum f]
    simp only [map_sum,evaluate,sum_filter]
  rw [he,← sum_fiberwise_of_maps_to (g := fun d : V →₀ ℕ => d.support)
    (t := t.powerset) (fun d hd => mem_powerset.mpr (mem_filter.mp hd).2)]
  apply sum_congr rfl
  intro s hs
  unfold aggregate
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [mem_filter]
  have := mem_powerset.mp hs
  grind

omit [Fintype V] in
theorem threshold (f : MvPolynomial V R) (t : Finset V)
    (h : ∀ s ⊂ t, eval (point R s) f = 0) : aggregate f t = eval (point R t) f := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rw [observed, sum_eq_single t]
    · intro s hs hn
      have hh := Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs,hn⟩
      exact (ih s hh (fun u hu => h _ (lt_trans hu hh))).trans (h s hh)
    exact fun hn => (hn (mem_powerset.mpr Subset.rfl)).elim

omit [Fintype V] in
theorem part_term (d : V →₀ ℕ) (a : R) (v : Finset V) (h : d.support ⊆ v) (k : ℕ) :
    homogeneousComponent k (term v d a) =
      if k = d.support.card then C a * ∏ i ∈ d.support, X i else 0 := by
  have he : term v d a = C a * ∏ i ∈ d.support, X i := by
    unfold term
    congr 1
    apply prod_congr rfl
    intro i hi
    rw [power,ite_eq_left (h hi),pow_one]
  have hd : (term v d a).IsHomogeneous d.support.card := by
    have hh := term_homogeneous d a v
    have hx : ∑ i ∈ d.support, power v d i = d.support.card := by
      rw [sum_congr rfl (fun i hi => show power v d i = 1 from ite_eq_left (h hi))]
      simp
    rwa [hx] at hh
  rw [homogeneousComponent_of_mem hd,he]

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
