import MettapediaFourColor.StraightPoleHingeProfiles

/-!
# The numerical ceiling follows from the actual neighbouring stars
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t : W}

variable [Finite W] {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)

include geo row

omit [Finite W] in
theorem triple_right (a : G.degree (r 1) = 5) (b : G.degree (r 2) = 5)
    (c : G.degree (r 3) = 5) : ¬ Badge G (r 1) :=
  end_free (row.edge geo.triangular 1) (row.edge geo.triangular 2) a b c
    (row.dist.ne (by decide)) (row.no_chord geo 1 3 (by decide) (by decide))

omit [Finite W] in
theorem triple_left (a : G.degree (r 6) = 5) (b : G.degree (r 5) = 5)
    (c : G.degree (r 4) = 5) : ¬ Badge G (r 6) :=
  end_free (row.edge geo.triangular 5).symm (row.edge geo.triangular 4).symm a b c
    (row.dist.ne (by decide)) (row.no_chord geo 6 4 (by decide) (by decide))

include dh

theorem singles (p : G.degree (r 0) = 5) (l : G.degree (r 6) ≠ 5)
    (m : G.degree (r 1) ≠ 5) (hit : Badge G (r 0)) :
    Aim G (r 0) (r 6) ∧ Aim G (r 0) (r 1) :=
  tips geo p dh hit (row.order 6) (row.order 0) l m

theorem unmarked (quiet : QuietWings G) (p : G.degree (r 0) = 5)
    (l : G.degree (r 6) ≠ 5) (m : G.degree (r 1) ≠ 5)
    (e : (G.degree (r 2) = 5 ∧ G.degree (r 3) = 5) ∨
      (G.degree (r 5) = 5 ∧ G.degree (r 4) = 5)) : ¬ Badge G (r 0) := by
  intro t
  obtain ⟨u, v⟩ := singles geo dh row p l m t
  rcases e with ⟨a, b⟩ | ⟨a, b⟩
  · exact (outgoing geo dh (row.add 1) quiet m p a (.inr b)).1 v
  exact (outgoing geo dh (row.add 6) quiet l a p (.inl b)).2.1 u

theorem down (quiet : QuietWings G) (b : G.degree (r 0) ≠ 5) (l : G.degree (r 6) = 5)
    (m : G.degree (r 1) = 5) (active : G.degree (r 5) = 5 ∨ G.degree (r 2) = 5) :
    slot G h (r 0) ≤ -1 := by
  rw [(outgoing geo dh row quiet b l m active).2.2]
  rcases active with e | e
  · have := toll_pos (r := G.degree (r 2) = 5) (s := Badge G (r 6)) (t := Badge G (r 1)) e
    omega
  rw [toll_swap]
  have := toll_pos (r := G.degree (r 5) = 5) (s := Badge G (r 1)) (t := Badge G (r 6)) e
  omega

theorem down_two (quiet : QuietWings G) (b : G.degree (r 0) ≠ 5) (l : G.degree (r 6) = 5)
    (m : G.degree (r 1) = 5) (active : (G.degree (r 5) = 5 ∧ G.degree (r 2) = 5) ∨
      (G.degree (r 5) = 5 ∧ G.degree (r 4) = 5) ∨ (G.degree (r 2) = 5 ∧ G.degree (r 3) = 5)) :
    slot G h (r 0) ≤ -2 := by
  rw [(outgoing geo dh row quiet b l m (by tauto)).2.2]
  rcases active with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
  · have := toll_pair (s := Badge G (r 6)) (t := Badge G (r 1)) x y
    omega
  · have := toll_pos' (r := G.degree (r 2) = 5) (t := Badge G (r 1)) x
      (triple_left geo row l x y)
    omega
  rw [toll_swap]
  have := toll_pos' (r := G.degree (r 5) = 5) (t := Badge G (r 6)) x
    (triple_right geo row m x y)
  omega

theorem upper (quiet : QuietWings G) :
    slot G h (r 0) ≤ limit (fun i => decide (G.degree (r i) = 5)) := by
  simp only [limit,
    decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true]
  by_cases p : G.degree (r 0) = 5
  · rw [ite_eq_left p, occupied geo dh row p]
    by_cases l : G.degree (r 6) = 5
    · by_cases m : G.degree (r 1) = 5 <;> simp [arm, l, m]
    by_cases m : G.degree (r 1) = 5
    · simp [arm, l, m]
    simp only [arm, l, m, false_or, ↓reduceIte]
    split
    · rename_i e
      simp [extra, unmarked geo dh row quiet p l m e]
    have := extra_le (G := G) (p := r 0)
    omega
  rw [ite_eq_right p]
  split
  · rename_i e
    split
    · exact down_two geo dh row quiet p e.1 e.2 (by tauto)
    split
    · exact down geo dh row quiet p e.1 e.2 ‹_›
    rw [landing geo dh row p e.1 e.2]
    have := cargo_le (G := G) (h := r 0) (x := r 6) (y := r 1)
    omega
  exact (space geo row p (by tauto)).le

end
end FourColor.Augment.Local.Straight.Surround.Hinge
