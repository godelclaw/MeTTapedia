import MettapediaFourColor.LocalPortRollingRibbon

/-!
# Recognizing consecutive triangles in either orientation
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
  {a b c d e : W}

structure Turn (G : SimpleGraph W) (a b c d : W) : Prop where
  ab : G.Adj a b
  ac : G.Adj a c
  bc : G.Adj b c
  bd : G.Adj b d
  cd : G.Adj c d
  ne : a ≠ d

omit [Finite W] in
theorem Turn.force (geo : WheelGeometricDomain.Data R) (h : Turn G a b c d) :
    d = other G b c a :=
  eq_other geo h.bc h.ab.symm h.ac.symm h.bd h.cd h.ne

theorem Turn.rim (geo : WheelGeometricDomain.Data R)
    (h : Turn G a b c d) (deg : G.degree c = 6) (t : Corner R c b a) :
    ∃ l : Fin 6 → W, RimAt R c l ∧ l 0 = a ∧ l 1 = b ∧ l 2 = d := by
  obtain ⟨l, row, ea, eb⟩ := RimAt.start geo deg t
  subst a b
  exact ⟨l, row, rfl, rfl, unique_other geo h.bc h.ab.symm h.ac.symm
    (row.edge geo.triangular 1) (row.order 2).2.1 (row.dist.ne (by decide)) h.bd h.cd h.ne⟩

omit [Finite W] in
theorem Turn.extra (geo : WheelGeometricDomain.Data R)
    (t : Turn G b c d e) {l : Fin 6 → W} (row : RimAt R c l)
    (eb : l 1 = b) (ed : l 2 = d) : l 3 = e := by
  subst b d
  exact unique_other geo t.bc t.ab.symm t.ac.symm (row.order 3).2.1
    (row.edge geo.triangular 2) (row.dist.ne (by decide)) t.bd t.cd t.ne

def Realised (R : Data G) (P : Plate) (p : P.Cell → W) :=
  ∃ z, P.Chart R z ∧ z ∘ P.base = p

def Native (R : Data G) (P : Plate) (p : P.Cell → W) :=
  ∃ z, Frame.At R z ∧ z ∘ P.base = p

omit [Finite W] in
theorem orient {P : Plate} {p : P.Cell → W} (geo : WheelGeometricDomain.Data R)
    (h : Turn G a b c d)
    (supply : ∀ {U : Data G}, WheelGeometricDomain.Data U → Corner U c b a → Realised U P p) :
    Native R P p := by
  rcases geo.triangle_facial c b a h.bc.symm h.ab.symm h.ac with f | f
  · obtain ⟨z, ch, fixed⟩ := supply geo f
    exact ⟨z, .inl ch, fixed⟩
  obtain ⟨z, ch, fixed⟩ := supply (reflect_geo geo) (reflect_corner.mpr f)
  exact ⟨z, .inr ch, fixed⟩

end
end FourColor.Augment.Local.Port.Dual.Rolling
