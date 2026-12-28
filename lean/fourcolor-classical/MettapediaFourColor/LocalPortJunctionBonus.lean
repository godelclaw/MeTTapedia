import MettapediaFourColor.LocalPortJunctionLight

/-!
# Two refusals force a shared bonus

In a triple of high neighbours of an isolated five, the total
payment is at least two. The delicate case is refusal on both
sides. Then the common seven is flanked by two eights, and the
arms force its two remaining five neighbours. Neither can take
a second unit there.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {p h : W}

theorem light_loss (l : Light G p) (high : 7 ≤ G.degree h) (zero : give R h p = 0) :
    Refusal R h p := by
  simp only [give, seven, above, l, ite_true] at zero
  split_ifs at zero <;> omega

theorem light_seven (l : Light G p) (high : G.degree h = 7) :
    1 ≤ give R h p := by
  simp only [give, seven, l, high, ite_true]
  split <;> omega

variable [Finite W] (geo : WheelGeometricDomain.Data R) {x : Fin 5 → W} (s : RimAt R p x)
include geo s

omit [Finite W] in
theorem double_refusal (a : Refusal R (x 0) p) (b : Refusal R (x 2) p) :
    Bonus R (x 1) p := by
  obtain ⟨_, _, ⟨q, z, dq, dz, hq, qz⟩, _⟩ := a.2.2 _ s rfl
  obtain ⟨_, _, _, ⟨u, y, du, dy, ku, uy⟩⟩ := b.2.2 _ (s.add 2) rfl
  intro r t e
  have p1 : r 1 = x 0 := by
    have t0 := t.order 0
    rw [e] at t0
    exact corner_left_unique t0 (Corner.rotate _ geo.triangular (s.order 0))
  have p2 : r 2 = q := by
    have t1 := t.order 1
    rw [p1] at t1
    exact corner_left_unique t1 hq
  have p3 : r 3 = z := by
    have t2 := t.order 2
    rw [p2] at t2
    exact corner_left_unique t2 qz
  have p6 : r 6 = x 2 := by
    have t6 : Corner R (x 1) (r 0) (r 6) := t.order 6
    rw [e] at t6
    exact distinct_next R t6 (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular
      (s.order 1)))
  have p5 : r 5 = u := by
    have t5 : Corner R (x 1) (r 6) (r 5) := t.order 5
    rw [p6] at t5
    exact distinct_next R t5 (reflect_corner.mp ku)
  have p4 : r 4 = y := by
    have t4 : Corner R (x 1) (r 5) (r 4) := t.order 4
    rw [p5] at t4
    exact distinct_next R t4 (reflect_corner.mp uy)
  rw [p1, p2, p3, p4, p5, p6]
  exact ⟨a.1, dq, dz, dy, du, b.1⟩

omit [Finite W] in
theorem three_high (l : Light G p)
    (u : 7 ≤ G.degree (x 0)) (v : 7 ≤ G.degree (x 1)) (w : 7 ≤ G.degree (x 2)) :
    2 ≤ give R (x 0) p + give R (x 1) p + give R (x 2) p := by
  by_cases mid : give R (x 1) p = 0
  · obtain ⟨d2, d0, _⟩ := (light_loss l v mid).2.2 _ (s.add 1) rfl
    have a : 1 ≤ give R (x 0) p := light_seven l d0
    have b : 1 ≤ give R (x 2) p := light_seven l d2
    omega
  by_cases left : give R (x 0) p = 0
  · by_cases right : give R (x 2) p = 0
    · have a := light_loss l u left
      have e := double_refusal geo s a (light_loss l w right)
      have deg := (a.2.2 _ s rfl).1
      have : give R (x 1) p = 2 := by simp [give, deg, seven, l, e]
      omega
    omega
  omega

omit [Finite W] in
theorem isolated_funded (l : Light G p) (high : ∀ i, 7 ≤ G.degree (x i)) :
    4 ≤ ∑ h ∈ G.neighborFinset p, give R h p := by
  have part (i : Fin 5) :
      2 ≤ give R (x i) p + give R (x (1+i)) p + give R (x (2+i)) p := by
    simpa only [zero_add] using three_high geo (s.add i) l (high _) (high _) (high _)
  have all := Finset.sum_le_sum (s := Finset.univ) fun i _ => part i
  have shift (j : Fin 5) : (∑ i, give R (x (j+i)) p) = ∑ i, give R (x i) p :=
    Equiv.sum_comp (Equiv.addLeft j) (fun i => give R (x i) p)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, shift, shift,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at all
  rw [around s (fun h => give R h p)]
  omega

omit geo [Finite W] in
theorem pair_funded (l : Light G p) (pair : G.degree (x 0) = 5)
    (d1 : 7 ≤ G.degree (x 1)) (d2 : 7 ≤ G.degree (x 2))
    (d3 : 7 ≤ G.degree (x 3)) (d4 : 7 ≤ G.degree (x 4)) :
    4 ≤ ∑ h ∈ G.neighborFinset p, give R h p := by
  have le (i) (d : 7 ≤ G.degree (x i)) : 1 ≤ give R (x i) p := by
    by_contra! less
    exact (light_loss (R := R) l d (by omega)).2.1 _ (s.spoke 0) pair
  have a := le 1 d1
  have b := le 2 d2
  have c := le 3 d3
  have d := le 4 d4
  rw [around s (fun h => give R h p), Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change 4 ≤ give R (x 0) p + (give R (x 1) p + (give R (x 2) p +
    (give R (x 3) p + give R (x 4) p)))
  omega

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
