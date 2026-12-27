import Mettapedia.Combinatorics.WitnessRigidity.GaussianStarModel

/-!
# A minimum pair of opposite terms in any normalized circuit relation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianStar
open AddMonoidAlgebra Complex PhaseChoice GaussianTerm Finset
open scoped Classical

variable {F : Frame} {y z : Row} {i j k : Idx}

theorem minimum_pair {n : ℕ} [NeZero n] {c : Fin n → P} {d : Fin n → ℤ}
    (sh : ∀ i, Shape (c i) (d i)) {u : Fin n → Term}
    (h : ∑ i, c i * (u i).pol = 0) :
    ∃ i j, i ≠ j ∧ u j = -u i ∧ ∀ k, (u i).deg ≤ (u k).deg := by
  obtain ⟨v,hv,m⟩ := exists_min_image univ (fun i => (u i).deg) univ_nonempty
  let e := (u v).deg
  let S := univ.filter (fun i => (u i).deg = e)
  have ne : S.Nonempty := ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  have eq (i) (hi : i ∈ S) : (u i).deg = e := (mem_filter.mp hi).2
  have zero : ∑ i ∈ S, (c i).coeff 0 * (u i).phase = 0 := by
    have coeff := congrArg (fun p : P => p.coeff e) h
    simp only [coeff_sum,Finsupp.finsetSum_apply,coeff_zero,Finsupp.zero_apply] at coeff
    have all : ∑ i ∈ S, (c i * (u i).pol).coeff e = 0 := by
      refine (sum_filter_of_ne ?_).trans coeff
      intro i hi nz
      exact (lt_or_eq_of_le (m i hi)).resolve_left (fun l => nz ((sh i).below l)) |>.symm
    refine (sum_congr rfl ?_).trans all
    intro i hi
    rw [Term.translate,eq i hi,sub_self]
  obtain ⟨i,hi,j,hj,lt,en⟩ :=
    opposite (a := fun i => (c i).coeff 0) (f := fun i => (u i).phase)
      (fun i _ => (sh i).start) ne (fun i _ => (u i).quartic) zero
  refine ⟨i,j,lt.ne,Term.ext ((eq j hj).trans (eq i hi).symm)
    (neg_eq_iff_eq_neg.mp en.symm),?_⟩
  intro k
  rw [eq i hi]
  exact m k (mem_univ _)

theorem third (h : i ≠ j) : ∃ k, Tri i j k := by
  revert i j
  unfold Tri
  decide

theorem Miss.gap (b : Miss y) (a : F.Solves y) : ∃ k, Gap y k := by
  let u : Fin 4 → Term := Fin.cons 1 y
  let c : Fin 4 → P := Fin.cons F.C F.A
  let d : Fin 4 → ℤ := Fin.cons F.D F.d
  have sh (i) : Shape (c i) (d i) := by
    cases i using Fin.cases
    · simpa [c,d] using F.center
    · simpa [c,d] using F.side _
  have s : ∑ i, c i * (u i).pol = 0 := by
    simpa [Fin.sum_univ_succ,c,u,Frame.Solves] using a
  obtain ⟨i,j,ne,e,m⟩ := minimum_pair sh s
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (ne rfl).elim
    | succ j => exact (b j (by simpa [Hits,u] using e)).elim
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      have t : (1 : Term) = -y i := by simpa [u] using e
      exact (b i (Term.injective (by rw [Term.pol_neg, t, Term.pol_neg, neg_neg]))).elim
    | succ j =>
      obtain ⟨k,h⟩ := third (show i ≠ j from fun r => ne (congrArg Fin.succ r))
      exact ⟨k,b,i,j,h,by simpa [u] using e,by simpa [u] using m 0,
        by simpa [u] using m k.succ⟩

end Mettapedia.Combinatorics.WitnessRigidity.GaussianStar
