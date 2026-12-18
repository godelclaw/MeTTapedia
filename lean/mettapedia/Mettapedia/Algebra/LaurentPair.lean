import Mettapedia.Algebra.LaurentExterior

/-!
# Simultaneous difference division for two arguments

The two sets of Laurent variables can coincide or be inverses of each
other. A primitive in the first argument need not be closed in the second.
The correction below removes that error. For two degree-one arguments
it uses vanishing first moments. For two degree-two arguments in four
dimensions an exterior degree count suffices.
-/

noncomputable section
set_option autoImplicit false

namespace Mettapedia.Algebra.Laurent.Form

variable {J D P : Type*} [DecidableEq J] [LinearOrder D] [Fintype D] [AddCommGroup P]
  {i j : J} {p q : ℕ} {x : Form J D P}

theorem swap_boundary (h : i ≠ j) (v w : D → P) (x : Form J D P) :
    boundary i v (boundary j w x) = boundary j w (boundary i v x) :=
  LinearMap.congr_fun (boundary_comm h v w) x

theorem swap_fill (h : i ≠ j) (v : D → P) (a : Frame D P)
    (ho : ∀ d e, (a.axis d).pos (v e) = 0) (x : Form J D P) :
    boundary i v (fill j a x) = fill j a (boundary i v x) :=
  LinearMap.congr_fun (boundary_fill_comm h v a ho) x

/-- Fill the defect of closure in the second argument once more
in the first argument. -/
def defect (i j : J) (a : Frame D P) (w : D → P) (x : Form J D P) : Form J D P :=
  fill i a (boundary j w (fill i a x))

theorem defect_left (h : i ≠ j) (a : Frame D P) (w : D → P) (hi : Degree i p x) :
    Degree i (p+2) (defect i j a w x) :=
  degree_fill (degree_boundary_other h (degree_fill hi a _) w) a _

theorem defect_right (h : i ≠ j) (a : Frame D P) (w : D → P) (hj : Degree j q x) :
    Degree j (q-1) (defect i j a w x) :=
  degree_fill_other h.symm (degree_boundary (degree_fill_other h.symm hj a _) w) a _

theorem boundary_defect (h : i ≠ j) (a : Frame D P) (w : D → P)
    (hi : Degree i p x) (hp : 0 < p) (ci : boundary i a.steps x = 0)
    (cj : boundary j w x = 0) :
    boundary i a.steps (defect i j a w x) = boundary j w (fill i a x) := by
  apply (degree_boundary_other h (degree_fill hi a _) w).solve a (Nat.succ_pos p)
  change boundary i a.steps (boundary j w (fill i a x)) = 0
  rw [swap_boundary h, hi.solve a hp ci, cj]

/-- A preimage of the defect modulo a boundary suffices. -/
theorem correct (h : i ≠ j) (a : Frame D P) (w : D → P)
    (hi : Degree i p x) (hp : 0 < p) (ci : boundary i a.steps x = 0)
    (cj : boundary j w x = 0) {z : Form J D P}
    (hz : boundary i a.steps (boundary j w z) = boundary i a.steps (defect i j a w x)) :
    boundary i a.steps (fill i a x - boundary i a.steps z) = x ∧
    boundary j w (fill i a x - boundary i a.steps z) = 0 := by
  constructor
  · rw [map_sub, hi.solve a hp ci, boundary_twice, sub_zero]
  · rw [map_sub, swap_boundary h.symm, hz, boundary_defect h a w hi hp ci cj, sub_self]

/-- Correction preserving the two exterior degrees before the last lift. -/
theorem correct_degree (h : i ≠ j) (a : Frame D P)
    (hi : Degree i p x) (hj : Degree j q x) {z : Form J D P}
    (zi : Degree i (p+2) z) (zj : Degree j q z) :
    Degree i (p+1) (fill i a x - boundary i a.steps z) ∧
    Degree j q (fill i a x - boundary i a.steps z) :=
  ⟨(degree_fill hi a _).sub (degree_boundary zi _),
    (degree_fill_other h.symm hj a _).sub (degree_boundary_other h.symm zj _)⟩

/-- The simultaneous preimage, whenever the correction itself lifts exactly. -/
def pair (i j : J) (a b : Frame D P) (x : Form J D P) : Form J D P :=
  fill j b (fill i a x - boundary i a.steps (fill j b (defect i j a b.steps x)))

theorem pair_degree (h : i ≠ j) (a b : Frame D P)
    (hi : Degree i p x) (hj : Degree j q x) (hq : 0 < q) :
    Degree i (p+1) (pair i j a b x) ∧ Degree j (q+1) (pair i j a b x) := by
  have zi : Degree i (p+2) (fill j b (defect i j a b.steps x)) :=
    degree_fill_other h (defect_left h a b.steps hi) b _
  have zj : Degree j q (fill j b (defect i j a b.steps x)) := by
    have := degree_fill (defect_right h a b.steps hj) b Finset.univ.toList
    rwa [Nat.sub_add_cancel hq] at this
  have hh := correct_degree h a hi hj zi zj
  exact ⟨degree_fill_other h hh.1 b _, degree_fill hh.2 b _⟩

theorem pair_of_lift (h : i ≠ j) (a b : Frame D P)
    (hi : Degree i p x) (hj : Degree j q x) (hp : 0 < p) (hq : 0 < q)
    (ci : boundary i a.steps x = 0) (cj : boundary j b.steps x = 0)
    (hz : boundary j b.steps (fill j b (defect i j a b.steps x)) = defect i j a b.steps x) :
    boundary i a.steps (boundary j b.steps (pair i j a b x)) = x := by
  have hh := correct h a b.steps hi hp ci cj (congrArg (boundary i a.steps) hz)
  have hy : Degree j q (fill i a x - boundary i a.steps
      (fill j b (defect i j a b.steps x))) := by
    have hj' := degree_fill (defect_right h a b.steps hj) b Finset.univ.toList
    rw [Nat.sub_add_cancel hq] at hj'
    exact (degree_fill_other h.symm hj a _).sub (degree_boundary_other h.symm hj' _)
  rw [pair, hy.solve b hq hh.2, hh.1]

/-- A transverse Laurent tensor with a degree-one second argument and
zero first moments factors through both differences. -/
theorem pair_first (h : i ≠ j) (a b : Frame D P) (hr : ∀ z, b.reset z = 0)
    (hi : Degree i p x) (hj : Degree j 1 x) (hp : 0 < p)
    (ci : boundary i a.steps x = 0) (cj : boundary j b.steps x = 0) (hx : FirstZero x) :
    boundary i a.steps (boundary j b.steps (pair i j a b x)) = x := by
  refine pair_of_lift h a b hi hj hp (by decide) ci cj ?_
  exact boundary_fill_zero b (defect_right h a b.steps hj)
    (vanishes_fill i a (firstZero_boundary j b.steps (vanishes_fill i a hx))) hr

/-- In dimension four, two transverse face arguments always admit
a simultaneous preimage in three-forms. -/
theorem pair_faces (h : i ≠ j) (a b : Frame D P) (hd : Fintype.card D ≤ 4)
    (hi : Degree i 2 x) (hj : Degree j 2 x)
    (ci : boundary i a.steps x = 0) (cj : boundary j b.steps x = 0) :
    boundary i a.steps (boundary j b.steps (pair i j a b x)) = x := by
  refine pair_of_lift h a b hi hj (by decide) (by decide) ci cj ?_
  apply (defect_right h a b.steps hj).solve b (by decide)
  have he := degree_boundary_other h (defect_left h a b.steps hi) b.steps
  have hc : boundary i a.steps (boundary j b.steps (defect i j a b.steps x)) = 0 := by
    rw [swap_boundary h, boundary_defect h a b.steps hi (by decide) ci cj, boundary_twice]
  have hz := (degree_fill he a Finset.univ.toList).top (by omega)
  rw [← he.solve a (by decide) hc, show fill i a _ = 0 from hz, map_zero]

/-- If a two-face tensor vanishes on potential inputs and has zero
value at the Laurent identity, it is a sum of the two cube boundaries.
The extra test is an affine curvature measurement. -/
theorem kernel_faces (h : i ≠ j) (a b : Frame D P) (hr : ∀ z, b.reset z = 0)
    (hi : Degree i 2 x) (hj : Degree j 2 x)
    (hc : boundary i a.steps (boundary j b.steps x) = 0) (hx : Vanishes x) :
    ∃ y z : Form J D P, Degree i 3 y ∧ Degree j 2 y ∧ Degree i 2 z ∧ Degree j 3 z ∧
      x = boundary i a.steps y + boundary j b.steps z := by
  let y := pair i j a b (boundary j b.steps x)
  have hy : boundary i a.steps (boundary j b.steps y) = boundary j b.steps x :=
    pair_first h a b hr (degree_boundary_other h hi _) (degree_boundary hj _) (by decide)
      hc (boundary_twice _ _ _) (firstZero_boundary _ _ hx)
  have hdy : Degree i 3 y ∧ Degree j 2 y :=
    pair_degree h a b (degree_boundary_other h hi _) (degree_boundary hj _) (by decide)
  let t := x - boundary i a.steps y
  have ht : boundary j b.steps t = 0 := by
    unfold t
    rw [map_sub, swap_boundary h.symm, hy, sub_self]
  have hti : Degree i 2 t := hi.sub (degree_boundary hdy.1 _)
  have htj : Degree j 2 t := hj.sub (degree_boundary_other h.symm hdy.2 _)
  refine ⟨y, fill j b t, hdy.1, hdy.2, degree_fill_other h hti b _, degree_fill htj b _, ?_⟩
  rw [htj.solve b (by decide) ht]
  unfold t
  abel

end Mettapedia.Algebra.Laurent.Form
