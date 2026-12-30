import MettapediaFourColor.LocalPortRollingChain

/-!
# Paths with only one or two hexagons
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32768

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {a b c d e : W}

abbrev one : Plate where
  n := 4
  k := 7
  long := by decide
  row := ![[6, 2, 1, 8, 7],
    [8, 0, 2, 3, 9],
    [3, 1, 0, 6, 5, 4],
    [9, 1, 2, 4, 10]]
  positive := by intro c; fin_cases c <;> decide

theorem one_ready : Ready one :=
  ⟨by decide +kernel,
    Junction.connectedVia one 2 (by decide +kernel),
    by decide +kernel,
    Junction.connectedVia one.back (2 : Fin 4) (by decide +kernel),
    by unfold mirrors; decide +kernel⟩

theorem one_grow : one.grows [2] [0, 1, 3] = true := by decide +kernel

abbrev two : Plate where
  n := 5
  k := 8
  long := by decide
  row := ![[7, 2, 1, 9, 8],
    [9, 0, 2, 3, 10],
    [4, 3, 1, 0, 7, 6],
    [10, 1, 2, 4, 12, 11],
    [12, 3, 2, 6, 5]]
  positive := by intro c; fin_cases c <;> decide

theorem two_ready : Ready two :=
  ⟨by decide +kernel,
    Junction.connectedVia two 2 (by decide +kernel),
    by decide +kernel,
    Junction.connectedVia two.back (2 : Fin 5) (by decide +kernel),
    by unfold mirrors; decide +kernel⟩

theorem two_grow : two.grows [2] [0, 1, 3, 4] = true := by decide +kernel

theorem one_native (geo : WheelGeometricDomain.Data R)
    (h : Turn G a b c d)
    (da : G.degree a = 5) (db : G.degree b = 5) (dc : G.degree c = 6) (dd : G.degree d = 5) :
    Native R one ![a, b, c, d] := by
  apply orient geo h
  intro U g f
  obtain ⟨l, row, ea, eb, ed⟩ := h.rim g dc f
  subst a b d
  let z : one.Label → W := ![l 0, l 1, c, l 2, l 3, l 4, l 5, c, c, c, c]
  have atCentre : one.Outline U [2] z := by
    constructor
    · intro i
      fin_cases i
      · exact da
      · exact db
      · exact dc
      · exact dd
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    intro j
    change Fin 6 at j
    fin_cases j
    · exact row.order 1
    · exact row.order 0
    · exact row.order 5
    · exact row.order 4
    · exact row.order 3
    · exact row.order 2
  obtain ⟨w, ch, fixed⟩ := full_rows g atCentre one_grow
  exact ⟨w, ch, fixed.trans (by funext i; change Fin 4 at i; fin_cases i <;> rfl)⟩

theorem two_native (geo : WheelGeometricDomain.Data R)
    (h : Turn G a b c d) (t : Turn G b c d e)
    (da : G.degree a = 5) (db : G.degree b = 5) (dc : G.degree c = 6) (dd : G.degree d = 6)
    (de : G.degree e = 5) :
    Native R two ![a, b, c, d, e] := by
  apply orient geo h
  intro U g f
  obtain ⟨l, row, ea, eb, ed⟩ := h.rim g dc f
  have ee := t.extra g row eb ed
  subst a b d e
  let z : two.Label → W := ![l 0, l 1, c, l 2, l 3, c, l 4, l 5, c, c, c, c, c]
  have atCentre : two.Outline U [2] z := by
    constructor
    · intro i
      fin_cases i
      · exact da
      · exact db
      · exact dc
      · exact dd
      · exact de
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    intro j
    change Fin 6 at j
    fin_cases j
    · exact row.order 2
    · exact row.order 1
    · exact row.order 0
    · exact row.order 5
    · exact row.order 4
    · exact row.order 3
  obtain ⟨w, ch, fixed⟩ := full_rows g atCentre two_grow
  exact ⟨w, ch, fixed.trans (by funext i; change Fin 5 at i; fin_cases i <;> rfl)⟩

structure Tests : Prop where
  short : close (layout one).unfilled = ∅
  second : close (layout two).unfilled = ∅
  long : LongTest

theorem Tests.ofPeriod (short : close (layout one).unfilled = ∅)
    (second : close (layout two).unfilled = ∅) (period : PeriodFour) : Tests :=
  ⟨short,second,.inl period⟩

theorem Tests.ofWords (short : close (layout one).unfilled = ∅)
    (second : close (layout two).unfilled = ∅)
    {X : Set (Word 9)} (single : ribbon.ByWords X) : Tests :=
  ⟨short,second,words_suffice single⟩

theorem short_repair {H : SimpleGraph W} {P : Plate} {v : P.Cell → W} {p : W → Ink}
    (geo : WheelGeometricDomain.Data R) (plane : Plane R) (ready : Ready P)
    (native : Native R P v) (pass : close (layout P).unfilled = ∅)
    (subgraph : H ≤ remove G v) (ok : Vertex.Proper (remove G v) p) :
    ∃ q, Vertex.Route H p q ∧ Vertex.Proper G q := by
  obtain ⟨z, ch, rfl⟩ := native
  have drawn := ready.draw geo plane ch
  let A := openWindow G z
  have occ : Located H G (layout P) A := Frame.located drawn subgraph
  by_contra! no
  have fail : Failure H G (Vertex.Route H p) := ⟨.orbit H p, no⟩
  have sub := goes (occ.consistent fail.stable) (occ.unfilled fail)
  rw [pass] at sub
  exact sub (show see A.graph A.rim p ∈ A.seen (Vertex.Route H p) from
    ⟨p, ok, .refl, rfl⟩)

end
end FourColor.Augment.Local.Port.Dual.Rolling
