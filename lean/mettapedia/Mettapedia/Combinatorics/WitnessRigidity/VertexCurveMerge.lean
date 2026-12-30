import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveInterpolate

/-!
# Sharp recurrence for two slices of any proper family
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

variable {n k i j : ℕ} {a b x y u v t : ℝ}


theorem ordered_merge {z w : ℝ} (ha : On n a b) (hu : On n u v)
    (hz : On (n+1) z w) (h : a+u = z) (hle : u ≤ a)
    (hl : 0 ≤ z) (hh : z ≤ 2^(n+1)-1) :
    min b u + v ≤ w := by
  obtain ⟨A,B,C,hA,hB,_,hm,he⟩ := split_curve hl hh hz
  rcases le_total u B with hc|hc
  · exact le_trans (add_le_add ((min_le_right _ _).trans hc) (hu.mono hB hc)) he.ge
  exact le_trans (add_le_add_left (min_le_left _ _) _)
    ((ha.spread hu hA hB (h.trans hm) hle (by linarith)).trans he.ge)

theorem merge {z w : ℝ} (ha : On n a b) (hu : On n u v)
    (hz : On (n+1) z w) (h : a+u = z) (hl : 0 ≤ z) (hh : z ≤ 2^(n+1)-1) :
    min b u + min v a ≤ w := by
  rcases le_total u a with hc|hc
  · exact le_trans (add_le_add_right (min_le_left _ _) _)
      (ordered_merge ha hu hz h hc hl hh)
  rw [add_comm]
  exact le_trans (add_le_add_right (min_le_left _ _) _)
    (ordered_merge hu ha hz ((add_comm _ _).trans h) hc hl hh)

theorem On.missing_one (h : On n (2^n) y) : y = 2^n - 1 :=
  h.unique (top n)

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
