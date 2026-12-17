import Mettapedia.Combinatorics.WitnessRigidity.MomentCells

/-!
# An inverse on the nonzero values excludes equality

A test function h is invisible when every small projection of f·h
vanishes. On a nonempty cell with at most the minimum weight, this
forces h to vanish there, provided the reciprocal values are
represented below the local order. For ternary affine h the reciprocal
is h itself.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  {f g h u v : Finset ι → K} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable [DecidableEq K]

omit [DecidableEq ι] in
theorem product_le (f g : Finset ι → K) : weight (f*g) ≤ weight f :=
  card_le_card (show hits (f*g) ⊆ hits f from
    fun _ e => mem_hits.mpr (left_ne_zero_of_mul (mem_hits.mp e)))

theorem zero_small (v : Vanishes f n) (w : weight f < 2^n) : f = 0 := by
  funext x
  by_contra nz
  exact w.not_ge (v.minimum (weight_pos.mpr ⟨x,nz⟩))

theorem vanish_on_cell (v : Vanishes (f*h) (k+1)) (mass : face f ∅ ∅ ≠ 0)
    (small : weight f ≤ 2^(k+1))
    (inverse : ∃ u, DegreeLE u k ∧ ∀ x, f x ≠ 0 → h x ≠ 0 → h x * u x = 1) :
    f*h = 0 := by
  obtain ⟨u,degree,inv⟩ := inverse
  by_cases lt : weight (f*h) < 2^(k+1)
  · exact zero_small v lt
  have eq : hits (f*h) = hits f := eq_of_subset_of_card_le
    (fun _ e => mem_hits.mpr (left_ne_zero_of_mul (mem_hits.mp e)))
    (small.trans (le_of_not_gt lt))
  have recovers : (fun x => (f*h) x * u x) = f := by
    funext x
    by_cases nz : f x = 0
    · simp [nz]
    have m : x ∈ hits (f*h) := eq.symm ▸ mem_hits.mpr nz
    rw [Pi.mul_apply,mul_assoc,inv x nz (right_ne_zero_of_mul (mem_hits.mp m)),mul_one]
  have z := degree.cost _ _ v
  rw [recovers] at z
  exact (mass (z _ (by simp))).elim

/-- Either a strict cardinality inequality, or a full cell and an
inverse polynomial, suffice for local detection. -/
theorem detect (p : Pivot f Y) (w : weight f < 2^n) (e : Window Y k n (f*h) 0)
    (bound : ∀ y ⊆ Y, (cell f Y y).card ≤ 2^(k+1))
    (edge : ∀ y ⊆ Y, (cell f Y y).card = 2^(k+1) →
      ∃ u, DegreeLE u k ∧ ∀ x ∈ cell f Y y, h x ≠ 0 → h x * u x = 1) :
    f*h = 0 := by
  funext x
  let y := x ∩ Y
  have sub : y ⊆ Y := inter_subset_right
  have order := e.cell_order (lt_of_le_of_lt (product_le ..) w) sub
  have a : piece (f*h) Y y = piece f Y y * h := by funext z; simp [piece,ite_mul]
  rw [a] at order
  have z : piece f Y y * h = 0 := by
    rcases (bound y sub).eq_or_lt with he|hl
    · obtain ⟨u,deg,r⟩ := edge y sub he
      apply vanish_on_cell order (by rw [piece_empty]; exact p.face_ne sub)
        (by rw [piece_weight,he])
      refine ⟨u,deg,fun z nz => r z (mem_cell.mpr ?_)⟩
      by_cases ze : z ∩ Y = y
      · exact ⟨by simpa [piece,ze] using nz,ze⟩
      simp [piece,ze] at nz
    exact zero_small order (lt_of_le_of_lt (product_le ..) (by rwa [piece_weight]))
  simpa [piece,y] using congrFun (a.trans z) x

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
