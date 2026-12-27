import Mettapedia.Combinatorics.WitnessRigidity.ClauseLiftGame

/-!
# The mass of the full rectangle for every odd charge
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
open Finset SignedSearch
open scoped Classical

noncomputable section

def oct (f : U → ℤ) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

theorem eight (f : U → ℤ) : ∑ i, f i = oct f := by
  simp only [U,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,oct,add_assoc]
  rfl

theorem distribution : (∑ t : E, ∑ r : U, weight t r) = 12 := by
  rw [Fintype.sum_prod_type]
  simp_rw [eight]
  decide +kernel

theorem change (h : U) (t : E) (q : U) (x : E) :
    (∑ p : U, score h x (t,(p,q))) = ∑ r, weight t r := by
  let k := h ^^^ ((x.1 &&& t.1) ^^^ bd (q ^^^ (x.2 &&& t.2)))
  have inv : ∀ a b : U, (a ^^^ b) ^^^ b = a := by decide +kernel
  let e : U ≃ U := ⟨fun p => p ^^^ k,fun p => p ^^^ k,fun p => inv p k,fun p => inv p k⟩
  apply Fintype.sum_equiv e
  intro p
  apply congrArg (weight t)
  exact (show ∀ a b c d : U, a ^^^ ((b ^^^ c) ^^^ d) = b ^^^ (a ^^^ (c ^^^ d)) by
    decide +kernel) h p (x.1 &&& t.1) (bd (q ^^^ (x.2 &&& t.2)))

theorem per_row (h : U) (x : E) : ∑ y, score h x y = 96 := by
  rw [Fintype.sum_prod_type]
  have e (t : E) : (∑ b : E, score h x (t,b)) = 8 * ∑ r, weight t r := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp_rw [change]
    simp [U]
  simp_rw [e,← mul_sum,distribution]
  norm_num

theorem full (h : U) : mass (score h) univ univ = 6144 := by
  rw [mass,sum_comm]
  simp_rw [per_row]
  simp [E,U]

end

end Mettapedia.Combinatorics.WitnessRigidity.ClauseLift
