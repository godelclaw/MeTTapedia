import Mettapedia.Combinatorics.WitnessRigidity.CompletionMomentLeading

/-!
# A normalized divided difference for arbitrary real nodes
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {A : Type*} [DecidableEq A] {s : Finset A} {v u : A → ℝ} {k : ℕ}
def coef (s : Finset A) (v : A → ℝ) (i : A) :=
  (∏ j ∈ s.erase i, (v i - v j))⁻¹

def norm (s : Finset A) (v : A → ℝ) := ∑ i ∈ s, |coef s v i|

def remainder (s : Finset A) (v u : A → ℝ) :=
  (∑ i ∈ s, coef s v i * u i) / norm s v

theorem regular (hv : Set.InjOn v s) {i : A} (hi : i ∈ s) :
    coef s v i ≠ 0 := by
  apply inv_ne_zero
  apply prod_ne_zero_iff.mpr
  intro j hj
  obtain ⟨hne,hm⟩ := mem_erase.mp hj
  exact sub_ne_zero.mpr (fun h => hne (hv hm hi h.symm))

theorem positive (hv : Set.InjOn v s) (hs : s.Nonempty) : 0 < norm s v :=
  sum_pos (fun _ hi => abs_pos.mpr (regular hv hi)) hs

theorem leading (hv : Set.InjOn v s) (P : Polynomial ℝ) (hd : P.degree < s.card) :
    ∑ i ∈ s, coef s v i * P.eval (v i) = P.coeff (s.card - 1) := by
  rw [Lagrange.coeff_eq_sum hv hd]
  exact sum_congr rfl fun i _ => by rw [div_eq_mul_inv,mul_comm,coef]

theorem annihilate (hv : Set.InjOn v s) (hs : s.card = k + 2)
    (P : Polynomial ℝ) (hd : P.natDegree ≤ k) :
    ∑ i ∈ s, coef s v i * P.eval (v i) = 0 := by
  have hh : P.degree < s.card := Polynomial.degree_le_natDegree.trans_lt (by
    exact_mod_cast (show P.natDegree < s.card by omega))
  rw [leading hv P hh,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

theorem balanced (hv : Set.InjOn v s) (hs : s.card = k + 2) :
    ∑ i ∈ s, coef s v i = 0 := by
  simpa using annihilate hv hs 1 (by simp)

end Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
