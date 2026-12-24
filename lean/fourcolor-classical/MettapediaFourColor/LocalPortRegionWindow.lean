import MettapediaFourColor.LocalPortRegionRun

/-!
# No repeated demand in ten consecutive matchings

A missed demand determines the position modulo five. Five steps later
the two exterior choices have reversed, ruling out that same demand
on the first return. This works at every starting time.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
namespace Five
variable {w : Fin 5 → V} {a b : Fin 5} {N : SimpleGraph V}

variable {X : ℕ → Stage K w} {n : ℕ}

include sphere g in
theorem Run.lap (r : Facial D w) (h : Run D X) (n : ℕ) :
    Clears D (X n).now (X (n+5)).now := by
  have p := h n
  have q := h (n+1)
  have s := h (n+2)
  have t := h (n+3)
  have u := h (n+4)
  have two : (X (n+2)).pos = (X n).pos+4 := by
    rw [q.mark,p.mark,add_assoc (X n).pos]
    rfl
  have three : (X (n+3)).pos = (X n).pos+1 := by
    rw [s.mark,two,add_assoc (X n).pos]
    rfl
  have four : (X (n+4)).pos = (X n).pos+3 := by
    rw [t.mark,three,add_assoc (X n).pos]
    rfl
  have zero : ∀ a : Fin 5, a+3+2 = a ∧ a+4+1 = a ∧ a+1+4 = a := by decide
  have bc := q.pair
  have ce := s.pair
  have ej := t.pair
  have jt := u.pair
  have hj := q.hold
  have hi := t.hold
  have five : ∀ a : Fin 5, a+2+3 = a := by decide
  rw [p.mark,five,add_assoc (X n).pos] at bc
  rw [two,add_assoc (X n).pos,add_assoc (X n).pos] at ce
  rw [three,add_assoc (X n).pos,add_assoc (X n).pos] at ej
  rw [four,(zero _).1,add_assoc (X n).pos] at jt
  rw [p.keep,p.mark,add_assoc (X n).pos] at hj
  rw [s.keep,three,(zero _).2.2] at hi
  exact first_lap sphere g (r (X n).pos) (X n).pair p.pair bc ce ej jt hj hi

def shift : ℕ → Fin 5
  | 0 => 0
  | k+1 => shift k + 2

omit [Fintype V] [DecidableEq V] in
theorem Run.position (h : Run D X) (n k : ℕ) :
    (X (n+k)).pos = (X n).pos + shift k := by
  induction k with
  | zero => simp [shift]
  | succ k ih =>
    rw [← Nat.add_assoc,(h (n+k)).mark,ih,shift,add_assoc]

include sphere g in
theorem Run.window (r : Facial D w) (h : Run D X) (n k : ℕ) (lo : 0 < k) (hi : k < 10) :
    Clears D (X n).now (X (n+k)).now := by
  by_cases eq : k = 5
  · subst k
    exact h.lap sphere g r n
  refine Active.clears sphere g (r.cycle sphere g) (X n).active (X (n+k)).active ?_
  rw [h.position]
  have nz : shift k ≠ 0 := by
    interval_cases k <;> first | decide +kernel | omega
  exact fun b => nz (add_left_cancel ((b.symm).trans (add_zero _).symm))

include sphere g in
theorem Run.sparse (r : Facial D w) (h : Run D X) (a : Demand D p)
    (n i j : ℕ) (hi : i < 10) (hj : j < 10)
    (x : Flat D (X (n + i)).now p) (y : Flat D (X (n + j)).now p) : i = j := by
  have only (u v : ℕ) (uv : u < v) (small : v < 10)
      (b : Flat D (X (n+u)).now p) (c : Flat D (X (n+v)).now p) : False := by
    have e := h.window sphere g r (n+u) (v-u) (by omega) (by omega)
    rw [show n+u+(v-u) = n+v by omega] at e
    exact hits_iff.mp (e p a b) c
  exact le_antisymm (le_of_not_gt fun t => only j i t hi y x)
    (le_of_not_gt fun t => only i j t hj x y)

end Five

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
