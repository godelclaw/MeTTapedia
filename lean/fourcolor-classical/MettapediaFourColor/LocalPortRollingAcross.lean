import MettapediaFourColor.LocalPortRollingPlate

/-!
# A common set of names for two overlapping charts
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {P : Plate} {z : P.Label → W}

variable {x y u v w : W}

/-- The third vertex on the other side of xy. Its value away from
interior edges of two incident triangles is immaterial. -/
def other (G : SimpleGraph W) (x y u : W) : W :=
  if h : ∃ v, G.Adj x v ∧ G.Adj y v ∧ u ≠ v then h.choose else x

omit [Finite W] in
theorem unique_other (geo : WheelGeometricDomain.Data R)
    (e : G.Adj x y) (a : G.Adj x u) (b : G.Adj y u)
    (p : G.Adj x v) (q : G.Adj y v) (d : u ≠ v)
    (s : G.Adj x w) (t : G.Adj y w) (r : u ≠ w) : v = w := by
  have left := geo.triangle_facial x y u e b a.symm
  have next := geo.triangle_facial x y v e q p.symm
  have last := geo.triangle_facial x y w e t s.symm
  have prev {i j} (k : Corner R x i y) (l : Corner R x j y) : i = j :=
    distinct_next (reflect R) (reflect_corner.mpr k) (reflect_corner.mpr l)
  rcases next with k | k <;> rcases last with l | l
  · exact distinct_next R k l
  · rcases left with m | m
    · exact (d (distinct_next R m k)).elim
    exact (r (prev m l)).elim
  · rcases left with m | m
    · exact (r (distinct_next R m l)).elim
    exact (d (prev m k)).elim
  exact prev k l

omit [Finite W] in
theorem eq_other (geo : WheelGeometricDomain.Data R)
    (e : G.Adj x y) (a : G.Adj x u) (b : G.Adj y u)
    (p : G.Adj x v) (q : G.Adj y v) (d : u ≠ v) : v = other G x y u := by
  have h : ∃ v, G.Adj x v ∧ G.Adj y v ∧ u ≠ v := ⟨v, p, q, d⟩
  rw [other, dite_eq_left h]
  exact unique_other geo e a b p q d h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2

def Across (P : Plate) (c : P.Cell) (i j m : P.Label) :=
  P.AtCell c i ∧ P.AtCell c j ∧ P.AtCell c m ∧ j ≠ m ∧
  (P.Step c i j ∨ P.Step c j i) ∧ (P.Step c i m ∨ P.Step c m i)

instance (c : P.Cell) (i j m : P.Label) : Decidable (Across P c i j m) := by
  unfold Across
  infer_instance

theorem across (geo : WheelGeometricDomain.Data R) (h : P.Chart R z)
    {c : P.Cell} {i j m : P.Label} (t : Across P c i j m) :
    z m = other G (z (P.base c)) (z i) (z j) := by
  have edge {i j} (p : P.Step c i j ∨ P.Step c j i) : G.Adj (z i) (z j) := by
    rcases p with p | p
    · exact (Corner.rotate R geo.triangular (h.corner p)).1
    exact (Corner.rotate R geo.triangular (h.corner p)).1.symm
  exact eq_other geo (h.adj t.1) (h.adj t.2.1) (edge t.2.2.2.2.1) (h.adj t.2.2.1)
    (edge t.2.2.2.2.2) (h.different geo t.2.1 t.2.2.1 t.2.2.2.1)

/-- The three central hexagons are ordered. Their nine exposed sites
are intrinsic to this order, independent of the side used to read it. -/
def surround (G : SimpleGraph W) (x y v : W) : Fin 9 → W :=
  let ab := other G x y v
  let ac := other G x v y
  let bc := other G y v x
  ![other G v bc y, other G v ac x, ac, other G x ac v, other G x ab y, ab,
    other G y ab x, other G y bc v, bc]

def window (G : SimpleGraph W) (a : Fin 3 → W) : Window W 9 :=
  ⟨erase G (fun x => ∃ j, a j = x), surround G (a 0) (a 1) (a 2)⟩

def Aligned (P : Plate) (a : Fin 3 → P.Cell) (r : Fin 9 → P.Label) :=
  Across P (a 0) (P.base (a 1)) (P.base (a 2)) (r 5) ∧
  Across P (a 0) (P.base (a 2)) (P.base (a 1)) (r 2) ∧
  Across P (a 1) (P.base (a 2)) (P.base (a 0)) (r 8) ∧
  Across P (a 0) (r 5) (P.base (a 1)) (r 4) ∧
  Across P (a 0) (r 2) (P.base (a 2)) (r 3) ∧
  Across P (a 1) (r 5) (P.base (a 0)) (r 6) ∧
  Across P (a 1) (r 8) (P.base (a 2)) (r 7) ∧
  Across P (a 2) (r 8) (P.base (a 1)) (r 0) ∧
  Across P (a 2) (r 2) (P.base (a 0)) (r 1)

instance (a : Fin 3 → P.Cell) (r : Fin 9 → P.Label) : Decidable (Aligned P a r) := by
  unfold Aligned
  infer_instance

theorem aligned (geo : WheelGeometricDomain.Data R) (h : P.Chart R z)
    {a : Fin 3 → P.Cell} {r : Fin 9 → P.Label} (t : Aligned P a r) :
    z ∘ r = surround G (z (P.base (a 0))) (z (P.base (a 1))) (z (P.base (a 2))) := by
  obtain ⟨ab, ac, bc, e4, e3, e6, e7, e0, e1⟩ := t
  unfold surround
  rw [← across geo h ab, ← across geo h ac, ← across geo h bc]
  funext i
  fin_cases i
  · exact across geo h e0
  · exact across geo h e1
  · rfl
  · exact across geo h e3
  · exact across geo h e4
  · rfl
  · exact across geo h e6
  · exact across geo h e7
  · rfl

end
end FourColor.Augment.Local.Port.Dual.Rolling
