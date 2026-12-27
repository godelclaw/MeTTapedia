import Mettapedia.Combinatorics.WitnessRigidity.GaussianSharpCheck

/-!
# Each rank-two class of the example contains at most two rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianSharp
open AddMonoidAlgebra GaussianTerm GaussianCover Matrix Finset
open scoped Classical

variable {r s t : R} {a b c : Col}

theorem apart : Laurent.Distinct A id := by
  intro i j n q e
  obtain ⟨r,s,h⟩ := columns i j n
  apply h
  have p : A r i * A s j = A r j * A s i := by
    rw [show A r i = q*A r j from e r,show A s i = q*A s j from e s]
    ring
  have k : (data r i).pol * (data s j).pol = (data r j).pol * (data s i).pol := by
    apply IsFractionRing.injective P K
    rw [map_mul,map_mul]
    exact p
  apply GaussianInt.toComplex_injective
  simpa only [data,sample,map_mul,specialize] using congrArg atTwo k

theorem three (h : r < s) (k : s < t) (U : Set R) (a : r ∈ U) (b : s ∈ U) (c : t ∈ U) :
    3 ≤ Laurent.height A U := by
  let f : Fin 3 → U := ![⟨r,a⟩,⟨s,b⟩,⟨t,c⟩]
  have e : (fun i => (f i).val) = ![r,s,t] := by
    funext i
    fin_cases i <;> rfl
  have low := Matrix.rank_submatrix_le (A.submatrix (fun i : U => i.val) id)
    f (![0,1,2] : Fin 3 → Col)
  rw [Matrix.submatrix_submatrix,Function.id_comp,show (fun i : U => i.val) ∘ f = _ from e,
    Matrix.rank_of_det_ne_zero (sound h k),Fintype.card_fin] at low
  exact low

theorem fiber (U : Finset R) (h : Laurent.height A (↑U) ≤ 2) : U.card ≤ 2 := by
  by_contra! p
  obtain ⟨V,s,e⟩ := exists_subset_card_eq (show 3 ≤ U.card from p)
  let f := V.orderEmbOfFin e
  have m (i) : f i ∈ (↑U : Set R) := s (V.orderEmbOfFin_mem e i)
  have q := three (f.strictMono (show (0 : Fin 3) < 1 by decide))
    (f.strictMono (show (1 : Fin 3) < 2 by decide)) _ (m 0) (m 1) (m 2)
  omega

theorem lower {k : ℕ} (p : Laurent.Partition A 2 k) : 4 ≤ k := by
  obtain ⟨f,h⟩ := p
  have b (j : Fin k) : (univ.filter fun i => f i = j).card ≤ 2 := by
    apply fiber
    simpa using h j
  have q := sum_le_sum (s := univ) (fun j _ => b j)
  rw [sum_card_fiberwise_eq_card_filter] at q
  simp [R] at q
  omega

end Mettapedia.Combinatorics.WitnessRigidity.GaussianSharp
