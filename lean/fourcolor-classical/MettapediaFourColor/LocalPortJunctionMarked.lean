import MettapediaFourColor.LocalPortJunctionAssemble

/-!
# Payments visible across a single edge

Read the five neighbours of a pentagon starting at the recipient. The
middle of a block of three sevens receives two. A flank receives one
if it sees the adjacent pentagons and has no pentagon on its other
side. The definitions concern geometry alone.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h u v : W}

def Middle (R : Data G) (h p : W) : Prop :=
  G.degree p = 5 ∧ ∀ x : Fin 5 → W, RimAt R p x → x 0 = h →
    G.degree (x 1) ≠ 5 ∧ G.degree (x 2) = 5 ∧ G.degree (x 3) = 5 ∧ G.degree (x 4) ≠ 5

def Sevens (R : Data G) (h p : W) : Prop :=
  ∀ x : Fin 5 → W, RimAt R p x → x 0 = h → G.degree (x 1) = 7 ∧ G.degree (x 4) = 7

def Flank (R : Data G) (h p : W) : Prop :=
  G.degree p = 5 ∧ ∀ x : Fin 5 → W, RimAt R p x → x 0 = h →
    (G.degree (x 1) = 5 ∧ G.degree (x 2) = 5 ∧ G.degree (x 4) ≠ 5) ∨
    (G.degree (x 4) = 5 ∧ G.degree (x 3) = 5 ∧ G.degree (x 1) ≠ 5)

variable [Finite W]
include geo

theorem middleRow (pay : Middle R h p) (left : Corner R h p a) (right : Corner R h d p) :
    ∃ b c, RimAt R p ![h, a, b, c, d] ∧
      G.degree a ≠ 5 ∧ G.degree b = 5 ∧ G.degree c = 5 ∧ G.degree d ≠ 5 := by
  obtain ⟨b, c, row⟩ := spoke geo pay.1 left right
  exact ⟨b, c, row, pay.2 _ row rfl⟩

theorem bothSeven (pay : Middle R h p) (two : Sevens R h p)
    (left : Corner R h p a) (right : Corner R h d p) : G.degree a = 7 ∧ G.degree d = 7 := by
  obtain ⟨b, c, row⟩ := spoke geo pay.1 left right
  exact two _ row rfl

theorem flankRow (pay : Flank R h p) (left : Corner R h p a) (right : Corner R h d p) :
    ∃ b c, RimAt R p ![h, a, b, c, d] ∧
      ((G.degree a = 5 ∧ G.degree b = 5 ∧ G.degree d ≠ 5) ∨
       (G.degree d = 5 ∧ G.degree c = 5 ∧ G.degree a ≠ 5)) := by
  obtain ⟨b, c, row⟩ := spoke geo pay.1 left right
  exact ⟨b, c, row, pay.2 _ row rfl⟩

/-- If either end of the last pair pays, both rim stars have the
same fifth neighbour across the pair, itself a pentagon. -/
theorem endRows (pay : Flank R h u ∨ Flank R h v) (dc : G.degree c ≠ 5) (dg : G.degree d ≠ 5)
    (left : Corner R h u c) (near : Corner R h v u) (right : Corner R h d v) :
    ∃ i j t, RimAt R u ![h, c, i, t, v] ∧ RimAt R v ![h, u, t, j, d] ∧
      G.degree u = 5 ∧ G.degree v = 5 ∧ G.degree t = 5 := by
  rcases pay with e | e
  · obtain ⟨i, t, ru, ⟨bad, _⟩ | ⟨dv, dt, _⟩⟩ := flankRow geo e left near
    · omega
    obtain ⟨s, j, rv⟩ := spoke geo dv near right
    have eq : s = t := corner_left_unique (rv.order 1) (Corner.rotate _ geo.triangular (ru.order 3))
    subst s
    exact ⟨i, j, t, ru, rv, e.1, dv, dt⟩
  obtain ⟨t, j, rv, ⟨du, dt, _⟩ | ⟨bad, _⟩⟩ := flankRow geo e near right
  · obtain ⟨i, s, ru⟩ := spoke geo du left near
    have eq : t = s := corner_left_unique (rv.order 1) (Corner.rotate _ geo.triangular (ru.order 3))
    subst s
    exact ⟨i, j, t, ru, rv, du, e.1, dt⟩
  omega

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
