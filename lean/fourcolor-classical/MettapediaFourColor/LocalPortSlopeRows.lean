import MettapediaFourColor.LocalPortMomentDistinct
import MettapediaFourColor.LocalPortReverse

/-!
# Extending a 5, 5, 6 triangle across an adjacent hexagon
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {x y h r s : V} {b : Fin 7 → V}

/-- Start with x, y, h around the triangle of degrees 5, 5, 6. The second
hexagon j is the neighbour b₄ on the other side of yh. Its new exterior
neighbours are r and s. -/
abbrev tail (y h : V) (b : Fin 7 → V) (r s : V) : Fin 6 → V :=
  ![y, b 3, s, r, b 5, h]
abbrev rim (b : Fin 7 → V) (r s : V) : Fin 8 → V :=
  ![b 6, b 5, r, s, b 3, b 2, b 1, b 0]
abbrev boundary (b : Fin 7 → V) (r s : V) : Fin 8 → V :=
  ![b 6, b 0, b 1, b 2, b 3, s, r, b 5]
abbrev patch (x y h : V) (b : Fin 7 → V) (w : V) :=
  Triangle.inside x y h w ∨ w = b 4

structure Rows (R : Data G) (x y h : V) (b : Fin 7 → V) (r s : V) : Prop where
  core : Triangle.Rows R x y h b
  cap : RimAt R (b 4) (tail y h b r s)

theorem grow [Finite V] [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
    (f : Triangle.Rows R x y h b) (deg : G.degree (b 4) = 6) :
    ∃ r s, Rows R x y h b r s := by
  have side : Corner R y (b 4) (b 3) := f.b'.order 3
  have end₀ : Corner R h (b 5) (b 4) := f.c.order 2
  have end₁ : Corner R y h (b 4) := f.b'.order 4
  obtain ⟨q, a, q0, q1⟩ := RimAt.start geo deg (Corner.rotate _ geo.triangular side)
  have q5 : q 5 = h := by
    have e : Corner R (b 4) (q 0) (q 5) := a.order 5
    rw [q0] at e
    exact corner_left_unique (Corner.rotate _ geo.triangular e) end₁
  have q4 : q 4 = b 5 := by
    have e : Corner R (b 4) (q 5) (q 4) := a.order 4
    rw [q5] at e
    exact corner_left_unique (Corner.rotate _ geo.triangular e) end₀
  refine ⟨q 3, q 2, f, ?_⟩
  have read : q = tail y h b (q 3) (q 2) := by
    funext j
    fin_cases j
    exacts [q0, q1, rfl, rfl, q4, q5]
  rw [← read]
  exact a

namespace Rows

variable (f : Rows R x y h b r s)
include f

theorem clear [G.LocallyFinite] (geo : WheelGeometricDomain.Data R) :
    ¬ G.Adj (b 4) x ∧ ¬ G.Adj (b 4) (b 0) ∧ ¬ G.Adj (b 4) (b 1) ∧
    ¬ G.Adj (b 4) (b 2) ∧ ¬ G.Adj (b 4) (b 6) := by
  have jm : ¬ G.Adj (b 4) (b 0) := f.core.c.no_chord geo 2 5 (by decide) (by decide)
  have nh : ¬ G.Adj (b 1) h := f.core.a.no_chord geo 3 1 (by decide) (by decide)
  refine ⟨f.core.c.no_chord geo 2 0 (by decide) (by decide), jm, ?_,
    f.core.b'.no_chord geo 4 2 (by decide) (by decide),
    f.core.c.no_chord geo 2 4 (by decide) (by decide)⟩
  intro jn
  exact (geo.four_cycle_chord (b 4) (b 1) (b 0) h jn (f.core.a.edge geo.triangular 2).symm
    (f.core.c.spoke 5).symm (f.core.c.spoke 2)
    (fun e => (by decide : (4 : Fin 7) ≠ 0) (f.core.distinct geo e))
    (fun e => f.core.far 1 (.inr (.inr e)))).elim jm nh

theorem outside [G.LocallyFinite] (geo : WheelGeometricDomain.Data R) (i : Fin 8) :
    ¬ patch x y h b (boundary b r s i) := by
  have a (k : Fin 7) (ne : k ≠ 4) : ¬patch x y h b (b k) := by
    rintro (u|v)
    exacts [f.core.far _ u, ne (f.core.distinct geo v)]
  have c (k : Fin 6) (p : k ≠ 0) (q : k ≠ 5) :
      ¬patch x y h b (tail y h b r s k) := by
    rintro ((u|v|w)|z)
    exacts [(f.clear geo).1 (u ▸ f.cap.spoke k), p (f.cap.dist v), q (f.cap.dist w),
      (f.cap.spoke k).symm.ne z]
  fin_cases i
  exacts [a 6 (by decide), a 0 (by decide), a 1 (by decide), a 2 (by decide),
    a 3 (by decide), c 2 (by decide) (by decide), c 3 (by decide) (by decide), a 5 (by decide)]

theorem distinct [G.LocallyFinite] (geo : WheelGeometricDomain.Data R) :
    Function.Injective (boundary b r s) := by
  let d : Fin 8 → Fin 7 := ![6, 0, 1, 2, 3, 4, 4, 5]
  let e : Fin 8 → Fin 6 := ![0, 0, 0, 0, 1, 2, 3, 4]
  have at₁ (i : Fin 8) (ne : i.val < 4) : boundary b r s i = b (d i) := by
    fin_cases i <;> first | rfl | contradiction
  have at₂ (i : Fin 8) (ne : 4 ≤ i.val) : boundary b r s i = tail y h b r s (e i) := by
    fin_cases i <;> first | rfl | contradiction
  have seek (i : Fin 8) : G.Adj (b 4) (boundary b r s i) ↔ 4 ≤ i.val := by
    obtain ⟨_, u, v, w, z⟩ := f.clear geo
    refine ⟨fun h => ?_, fun h => (at₂ i h) ▸ f.cap.spoke (e i)⟩
    fin_cases i <;> try decide
    exacts [(z h).elim, (u h).elim, (v h).elim, (w h).elim]
  intro i j eq
  have t : 4 ≤ i.val ↔ 4 ≤ j.val := by rw [← seek, ← seek, eq]
  by_cases a : 4 ≤ i.val
  · rw [at₂ _ a, at₂ _ (t.mp a)] at eq
    have inj : ∀ i j : Fin 8, 4 ≤ i.val → 4 ≤ j.val → e i = e j → i = j := by
      unfold e
      decide +kernel
    exact inj i j a (t.mp a) (f.cap.dist eq)
  have c : i.val < 4 := by omega
  have l : j.val < 4 := by omega
  rw [at₁ _ c, at₁ _ l] at eq
  have inj : ∀ i j : Fin 8, i.val < 4 → j.val < 4 → d i = d j → i = j := by
    unfold d
    decide +kernel
  exact inj i j c l (f.core.distinct geo eq)

end Rows


end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
