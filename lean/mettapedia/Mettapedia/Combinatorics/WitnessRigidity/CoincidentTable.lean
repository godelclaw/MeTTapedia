import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceProbe
import Mettapedia.Combinatorics.WitnessRigidity.CoincidentSection

/-!
# Formal coefficients and evaluations at Boolean points
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Coincident
open Finset MvPolynomial BooleanSlice
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {R : Type*} [CommRing R]

noncomputable section

variable {f g : Finset V → R} {n m : ℕ}

def index (s : Finset V) := doubled ∅ s

def poly (f : Finset V → R) : MvPolynomial V R := ∑ s, monomial (index s) (f s)

omit [Fintype V] in
theorem index_support (s : Finset V) : (index s).support = s :=
  support_doubled _ _

omit [Fintype V] in
theorem index_value (s : Finset V) (i : V) :
    index s i = if i ∈ s then 1 else 0 := by
  change (if i ∈ s then if i ∈ (∅ : Finset V) then (2 : ℕ) else 1 else 0) = _
  simp

omit [Fintype V] in
theorem index_injective : Function.Injective (index (V := V)) := by
  intro s t h
  rw [← index_support s,h,index_support]

omit [Fintype V] in
theorem index_of_le {d : V →₀ ℕ} (h : ∀ i, d i ≤ 1) :
    index d.support = d := by
  ext i
  simp only [index_value,Finsupp.mem_support_iff]
  have := h i
  split <;> omega

theorem poly_eval (f : Finset V → R) (u : Finset V) :
    eval (point R u) (poly f) = zeta f u := by
  rw [poly,map_sum,zeta]
  have he : u.powerset = univ.filter (fun t => t ⊆ u) := by ext; simp
  simp only [evaluate,index_support,he,sum_filter]

theorem poly_coeff (f : Finset V → R) (u : Finset V) :
    coeff (index u) (poly f) = f u := by
  simp only [poly,coeff_sum,coeff_monomial,index_injective.eq_iff,sum_ite_eq',
    mem_univ,ite_true]

theorem poly_exact (f : Finset V → R) (d : V →₀ ℕ) :
    coeff d (poly f) = if ∀ i, d i ≤ 1 then f d.support else 0 := by
  split
  · rename_i h
    exact (congrArg (fun e => coeff e (poly f)) (index_of_le h).symm).trans (poly_coeff _ _)
  rename_i h
  rw [poly,coeff_sum]
  apply sum_eq_zero
  intro t _
  have hn : index t ≠ d := by
    rintro rfl
    exact h (fun i => by rw [index_value]; split <;> decide)
  simp [coeff_monomial,hn]

theorem poly_multi (f : Finset V → R) : Multi (poly f) := by
  intro i
  apply degreeOf_le_iff.mpr
  intro d hd
  have he := mem_support_iff.mp hd
  rw [poly_exact] at he
  by_contra hn
  exact he (ite_eq_right (fun h => hn (h i)))

def AgreesWithSelf (p : MvPolynomial V R) :=
  Multi p ∧ ∀ u, coeff (index u) p = eval (point R u) p

theorem coincident [CharP R 2] (f : Finset V → R) :
    AgreesWithSelf (poly (extend f)) := by
  refine ⟨poly_multi _,?_⟩
  intro u
  rw [poly_coeff,poly_eval,fixed]

end

end Mettapedia.Combinatorics.WitnessRigidity.Coincident
