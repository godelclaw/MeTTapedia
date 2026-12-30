import MettapediaFourColor.LocalPortChallenge

/-!
# Three exchanges across the face opposite a hexagon

A triangle xyz of pentagons and a hexagon h along xy share a seven-site
boundary. In cyclic order the sites touch h, h, hy, yz, z, zx, xh.
The two ways around the hexagon have the same weight in any closed
exterior. No reflection of the graph is used.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Trinity
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts PlanarCuts.Measure
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

abbrev A : Ink := (0,1)
abbrev B : Ink := (1,0)
abbrev C : Ink := (1,1)
abbrev Rim := Word 7

abbrev base (w : Rim) (x y z : Ink) :=
  x ≠ w 5 ∧ x ≠ w 6 ∧ y ≠ w 2 ∧ y ≠ w 3 ∧ z ≠ w 3 ∧ z ≠ w 4 ∧ z ≠ w 5 ∧
  x ≠ y ∧ y ≠ z ∧ z ≠ x

abbrev fill (w : Rim) :=
  ∃ h : Ink, h ≠ w 0 ∧ h ≠ w 1 ∧ h ≠ w 2 ∧ h ≠ w 6 ∧
  ∃ x : Ink, x ≠ h ∧ x ≠ w 5 ∧ x ≠ w 6 ∧
  ∃ y : Ink, y ≠ h ∧ y ≠ x ∧ y ≠ w 2 ∧ y ≠ w 3 ∧
  ∃ z : Ink, z ≠ x ∧ z ≠ y ∧ z ≠ w 3 ∧ z ≠ w 4 ∧ z ≠ w 5

variable {b : Measure 7}

private theorem advance {w v : Rim} {a : Ink} {t : Fin 7 → F2} {win : Rim → Prop}
    (fail : ∀ q, 0 < b.mass q → ¬win q) (nz : a ≠ 0) (go : directs win w a t)
    (toWord : ∀ i, paint w a t i = v i) : b.mass w ≤ b.mass v := by
  rw [← funext toWord]
  exact (push fail nz go).mass_le nz

private theorem drop0 (avoid : ∀ q, 0 < b.mass q → ¬fill q) :
    b.mass ![0,A,B,0,A,0,B] = 0 := by
  refine Nat.eq_zero_of_not_pos (forbid (a := C) (i := 6) avoid (by decide)
    (by decide +kernel) ?_)
  decide +kernel

private theorem drop1 (avoid : ∀ q, 0 < b.mass q → ¬fill q) :
    b.mass ![0,A,B,A,0,A,B] = 0 := by
  refine Nat.eq_zero_of_not_pos (forbid (a := B) (i := 0) avoid (by decide)
    (by decide +kernel) ?_)
  decide +kernel

private theorem drop2 (avoid : ∀ q, 0 < b.mass q → ¬fill q) :
    b.mass ![0,A,C,0,C,0,B] = 0 := by
  refine Nat.eq_zero_of_not_pos (forbid (a := C) (i := 6) avoid (by decide)
    (by decide +kernel) ?_)
  decide +kernel

private theorem drop3 (avoid : ∀ q, 0 < b.mass q → ¬fill q) :
    b.mass ![0,A,B,A,C,A,C] = 0 := by
  refine Nat.eq_zero_of_not_pos (forbid (a := B) (i := 6) avoid (by decide)
    (by decide +kernel) ?_)
  decide +kernel

private abbrev stop (w : Rim) := fill w ∨ w = ![0,A,C,0,C,0,B] ∨ w = ![0,A,B,A,C,A,C]

private theorem go00 (avoid : ∀ q, 0 < b.mass q → ¬stop q) :
    b.mass ![0,A,B,0,C,0,B] ≤ b.mass ![0,A,B,A,C,A,B] := by
  refine advance (t := ![0,0,0,1,0,1,0]) (a := A) avoid (by decide) ?_ (by decide +kernel)
  unfold directs changes
  decide +kernel

private theorem go01 (avoid : ∀ q, 0 < b.mass q → ¬stop q) :
    b.mass ![0,A,B,A,C,A,B] ≤ b.mass ![0,A,B,0,C,0,B] := by
  refine advance (t := ![0,0,0,1,0,1,0]) (a := A) avoid (by decide) ?_ (by decide +kernel)
  unfold directs changes
  decide +kernel

private theorem go10 (avoid : ∀ q, 0 < b.mass q → ¬fill q) :
    b.mass ![0,A,B,A,B,C,B] ≤ b.mass ![0,A,B,C,B,C,B] := by
  refine advance (t := ![0,0,0,1,0,0,0]) (a := B) avoid (by decide) ?_ (by decide +kernel)
  unfold directs changes
  decide +kernel

private theorem go11 (avoid : ∀ q, 0 < b.mass q → ¬fill q) :
    b.mass ![0,A,B,C,B,C,B] ≤ b.mass ![0,A,B,A,B,C,B] := by
  refine advance (t := ![0,0,0,1,0,0,0]) (a := B) avoid (by decide) ?_ (by decide +kernel)
  unfold directs changes
  decide +kernel

private theorem go20 (avoid : ∀ q, 0 < b.mass q → ¬fill q) :
    b.mass ![0,A,B,C,B,C,B] ≤ b.mass ![0,A,B,C,B,0,B] := by
  refine advance (t := ![0,0,0,0,0,1,0]) (a := C) avoid (by decide) ?_ (by decide +kernel)
  unfold directs changes
  decide +kernel

private theorem go21 (avoid : ∀ q, 0 < b.mass q → ¬fill q) :
    b.mass ![0,A,B,C,B,0,B] ≤ b.mass ![0,A,B,C,B,C,B] := by
  refine advance (t := ![0,0,0,0,0,1,0]) (a := C) avoid (by decide) ?_ (by decide +kernel)
  unfold directs changes
  decide +kernel

/-- The two relevant sets of three named patterns balance in every measure. -/
theorem equal (avoid : ∀ q, 0 < b.mass q → ¬fill q) :
    b.mass ![0,A,B,0,A,0,B] + b.mass ![0,A,B,0,C,0,B] + b.mass ![0,A,B,A,B,C,B] =
    b.mass ![0,A,B,A,0,A,B] + b.mass ![0,A,B,A,C,A,B] + b.mass ![0,A,B,C,B,0,B] := by
  have tight : ∀ q, 0 < b.mass q → ¬stop q := by
    rintro q pos (f|rfl|rfl)
    · exact avoid _ pos f
    · exact pos.ne (drop2 avoid).symm
    exact pos.ne (drop3 avoid).symm
  rw [drop0 avoid,drop1 avoid,le_antisymm (go00 tight) (go01 tight),
    le_antisymm (go10 avoid) (go11 avoid),le_antisymm (go20 avoid) (go21 avoid)]

end
end FourColor.Augment.Local.Port.Dual.Moment.Trinity
