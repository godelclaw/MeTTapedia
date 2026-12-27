import Mettapedia.Combinatorics.WitnessRigidity.CoreMinorBorder
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Pointwise limits of masked determinants, allowing divergence of individual terms
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CoreMinor
open Finset Matrix SubsetTest ResidualKernel SquarePair
open scoped Classical

variable {K V A : Type*} [Field K] [Fintype V] [DecidableEq V]
  [CommRing A] [Algebra K A] {n t h r : ℕ}

open EdgeRank TestTensor Equiv Filter
open scoped Topology

variable {T I : Type*} [Fintype T] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
  {l : Filter I} [l.NeBot]

omit [DecidableEq V] in
theorem to_border {f : I → Perm V → K} {y : Perm V → K} (tend : Tendsto f l (𝓝 y))
    {u : I → T → V → V → K} {c : I → T → K}
    (exp : ∀ i, Expansion (f i) (u i) (c i)) : Border T y := by
  intro p h
  have limit := (MvPolynomial.continuous_eval p).continuousAt.tendsto.comp tend
  have eq : ((fun a => MvPolynomial.eval a p) ∘ f) = fun _ => 0 :=
    funext fun i => h _ _ _ (exp i)
  rw [eq] at limit
  exact tendsto_nhds_unique limit tendsto_const_nhds

theorem pointwise (A : I → T → Matrix V V K) (c : I → T → K)
    (test : ∀ p : Perm V, Tendsto (fun i => ∑ j, c i j * det (A i j ⊙ point K p))
      l (𝓝 (permanent (point K p)))) : Border T (signValue K (Y := V)) := by
  let f := fun i p => signValue K p * ∑ j, c i j * det (A i j ⊙ point K p)
  refine to_border (l := l) (f := f) ?_ (u := fun i j v w => A i j w v) (c := c) ?_
  · refine tendsto_pi_nhds.mpr fun p => ?_
    have h := (test p).const_mul (signValue K p)
    rw [point_perm,mul_one] at h
    exact h
  intro i p
  simp only [f,Finset.mul_sum,point_det]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm,← mul_assoc (signValue K p),signs_square,one_mul]

theorem limits {m s : ℕ} (odd : (2 : K) ≠ 0) (size : 5*s+24*m ≤ n)
    (A : I → T → Matrix (Fin n) (Fin n) K) (c : I → T → K)
    (test : ∀ M, Tendsto (fun i => ∑ j, c i j * det (A i j ⊙ M)) l (𝓝 (permanent M))) :
    5^s * 6714^m ≤ Fintype.card T * (2^s * 70^m) :=
  mixed odd size (pointwise A c fun p => test (point K p))

end Mettapedia.Combinatorics.WitnessRigidity.CoreMinor
