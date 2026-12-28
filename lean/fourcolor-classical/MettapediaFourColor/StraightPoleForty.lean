import MettapediaFourColor.StraightPoleTripleForty

/-!
# Each large vertex saves at least forty units
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c d u : W}

open Port.Wheel Parallel Ternary

include geo in
theorem save_forty (stop : NoCap G) (alone : ApartBare G)
    (cov : Covered G) (guard : Protected G) (closed : NoOpen R)
    (high : 7 ≤ G.degree v) (bad : ¬Touch G v → ¬FitsRim R v) : 40 ≤ saved G v := by
  by_contra! cheap
  have lone := forty_lone geo stop alone cov guard closed high cheap
  have refuse := bad lone
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
  let d : G.Dart := ⟨(v,x),e⟩
  let low {n : ℕ} (i : Index n) : G.degree (petal R d i) = 5 ∨ G.degree (petal R d i) = 6 := by
    have t : G.degree (petal R d i) ≤ 6 :=
      le_of_not_gt (fun k => lone ⟨_,petal_adjacent R d _,k⟩)
    have m := geo.minimum_degree (petal R d i)
    omega
  let n := G.degree v - 5
  have deg : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (show 5 ≤ G.degree v by omega)).symm
  have w := rim_windows geo cov guard d deg high
  have read : saved G v = ∑ i : Index n, save G (petal R d i) :=
    sum_petals (R := R) d deg geo.cyclic _
  obtain ⟨a,b⟩ := w.totals
  rw [← read] at a b
  have cap {m : ℕ} (width : G.degree d.fst = m + 5) :
      floorSum (n := m) (fun i => G.degree (petal R d (-i))) ≤ 35 :=
    lone_old_floor _ (fun i => low (-i))
      ((flank_rim geo cov guard stop alone closed d width high true (fun _ => lone)).trans_lt cheap)
  have short {m : ℕ} (width : G.degree d.fst = m + 5) :
      floorSum (n := m) (fun i => G.degree (petal R d (-i))) ≤ 36 := (cap width).trans (by decide)
  have blocks {m : ℕ} (width : G.degree d.fst = m + 5) :
      ¬TightPair (n := m) (fun i => G.degree (petal R d (-i))) :=
    fun t => (show ¬36 ≤ 35 by decide) (t.1 ▸ cap width)
  have few : G.degree v = 7 ∨ G.degree v = 8 ∨ G.degree v = 9 ∨ G.degree v = 10 := by
    have bill := credit_rim (n := n) (fun i => G.degree (petal R d (-i)))
      (fun i => geo.minimum_degree _)
    have h := cap deg
    have hn : n + 5 = G.degree v := deg.symm
    omega
  rcases few with seven | eight | nine | ten
  · have empty : (∑ i : Index n, pent G (petal R d i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have no : G.degree (petal R d i) ≠ 5 :=
        fun five => refuse (single_seven seven lone (petal_adjacent R d i) five)
      simp [pent,no]
    rw [empty] at b
    omega
  · rcases eight_floor _ (fun i => low (-i)) (short (m := 3) eight) with u|u|u
    · exact refuse (marked_fit geo mirrorEight_order mirrorEight_repair d eight low u)
    · exact refuse (marked_fit geo splitEight_order splitEight_repair d eight low u)
    exact blocks eight u
  · rcases nine_floor _ (fun i => low (-i)) (short (m := 4) nine) with u|u|u
    · exact refuse (marked_fit geo splitNine_order splitNine_repair d nine low u)
    · exact refuse (marked_fit geo tripleNine_order tripleNine_repair d nine low u)
    exact blocks nine u
  rcases ten_floor _ (fun i => low (-i)) (short (m := 5) ten) with u|u
  · exact blocks ten u
  exact cheap.not_ge (triple_forty geo cov guard d ten high lone u)

end
end FourColor.Augment.Local.Straight.Surround
