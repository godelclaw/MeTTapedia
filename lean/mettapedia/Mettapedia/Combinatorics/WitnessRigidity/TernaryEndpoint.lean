import Mettapedia.Combinatorics.WitnessRigidity.SpinBase
import Mettapedia.Combinatorics.WitnessRigidity.BranchWeights

/-!
# Rigidity at exactly three halves of minimum weight

The finite classification is discharged by the kernel. The support
has at most 24 disjoint parallel cubes, with a single product shared
across branches for arbitrary independent weights.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Finset ι → F} {d m : ℕ}

theorem Spin.Quadratic.light_classification {A : ι → ι → F} (q : Spin.Quadratic f A)
    (pos : 0 < weight f) (lf : Spin.Light f) : Spin.Classification f A :=
  q.classify pos lf (Spin.throughEight ι)

theorem Spin.Quadratic.six {A : ι → ι → F} (q : Spin.Quadratic f A)
    (eq : 8 * weight f = 3 * 2^Fintype.card ι) : (Spin.vertices A).card ≤ 6 :=
  q.endpoint eq (Spin.throughEight ι)

theorem Vanishes.six (h : Vanishes f m) (hm : m+2 ≤ Fintype.card ι)
    (t : 2 * weight f = 3 * 2^m) :
    ∃ S T : Finset ι, S.card = m+2 ∧ T ⊆ S ∧ T.card ≤ 6 ∧ AffineProjection f S ∧
      DegreeLE (projected f S) 2 ∧ ∀ x, projected f S (x ∩ T) = projected f S x :=
  h.endpoint_core hm t (Spin.throughEight _)

theorem Vanishes.parallel_cubes (h : Vanishes f m) (t : 2 * weight f = 3 * 2^m) :
    ∃ C R q, C.card ≤ 24 ∧ m ≤ R.card + 4 ∧ ParallelCubes f C R q :=
  h.endpoint_cubes t (Spin.throughEight _)

theorem DegreeLE.parallel_cubes (h : DegreeLE f d) (hn : Fintype.card ι = d+m)
    (t : 2 * weight f = 3 * 2^m) :
    ∃ C R q, C.card ≤ 24 ∧ m ≤ R.card + 4 ∧ ParallelCubes f C R q :=
  h.endpoint_cubes hn t (Spin.throughEight _)

/-- The same free factors work for every semiring and choice of weights. -/
theorem DegreeLE.weighted_endpoint (h : DegreeLE f d) (hn : Fintype.card ι = d+m)
    (t : 2 * weight f = 3 * 2^m) :
    ∃ C S q, ∃ B : BranchMap ι, C.card ≤ 24 ∧ m ≤ S.card + 4 ∧
      ParallelCubes f C S q ∧ B.Reads C S q ∧
      ∀ {R : Type*} [CommSemiring R] (w : ι → F → R),
        partition (models f) w =
          (∑ t ∈ C, B.fixed q w t) * ∏ j ∈ S, (B.freeWeight w j 1 + B.freeWeight w j 0) := by
  obtain ⟨C,S,q,hc,hs,p⟩ := h.parallel_cubes hn t
  obtain ⟨B,hb⟩ := p.map
  exact ⟨C,S,q,B,hc,hs,p,hb,fun w => p.weighted hb w⟩

end Mettapedia.Combinatorics.WitnessRigidity
