import MettapediaFourColor.LocalPortMomentDistinct
import MettapediaFourColor.LocalPortReverse

/-!
# The pentagonal triangle opposite a hexagon
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Trinity
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {x y h t : V} {b : Fin 7 → V}

/-- Start with x,y,h around the triangle of degrees 5,5,6.
The third pentagon is b₂. Its one new exterior neighbour is t. -/
abbrev tail (x y : V) (b : Fin 7 → V) (t : V) : Fin 5 → V :=
  ![x,b 1,t,b 3,y]
abbrev rim (b : Fin 7 → V) (t : V) : Fin 7 → V :=
  ![b 6,b 5,b 4,b 3,t,b 1,b 0]
abbrev boundary (b : Fin 7 → V) (t : V) : Fin 7 → V :=
  ![b 6,b 0,b 1,t,b 3,b 4,b 5]
abbrev patch (x y h : V) (b : Fin 7 → V) (w : V) :=
  Triangle.inside x y (b 2) w ∨ w = h

structure Rows (R : Data G) (x y h : V) (b : Fin 7 → V) (t : V) : Prop where
  core : Triangle.Rows R x y h b
  cap : RimAt R (b 2) (tail x y b t)

theorem grow [Finite V] [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
    (f : Triangle.Rows R x y h b) (deg : G.degree (b 2) = 5) :
    ∃ t, Rows R x y h b t := by
  have side : Corner R x (b 2) (b 1) := f.a.order 3
  have end₀ : Corner R y (b 3) (b 2) := f.b'.order 2
  have end₁ : Corner R x y (b 2) := f.a.order 4
  obtain ⟨q,a,q0,q1⟩ := RimAt.start geo deg (Corner.rotate _ geo.triangular side)
  have q4 : q 4 = y := by
    have e : Corner R (b 2) (q 0) (q 4) := a.order 4
    rw [q0] at e
    exact corner_left_unique (Corner.rotate _ geo.triangular e) end₁
  have q3 : q 3 = b 3 := by
    have e : Corner R (b 2) (q 4) (q 3) := a.order 3
    rw [q4] at e
    exact corner_left_unique (Corner.rotate _ geo.triangular e) end₀
  refine ⟨q 2,f,?_⟩
  have read : q = tail x y b (q 2) := by
    funext j
    fin_cases j
    exacts [q0,q1,rfl,q3,q4]
  rw [← read]
  exact a

namespace Rows

variable (f : Rows R x y h b t)
include f

theorem tx : t ≠ x := fun e => (by decide : (2 : Fin 5) ≠ 0) (f.cap.dist e)
theorem ty : t ≠ y := fun e => (by decide : (2 : Fin 5) ≠ 4) (f.cap.dist e)
theorem tz : t ≠ b 2 := (f.cap.spoke 2).symm.ne

theorem clear [G.LocallyFinite] (geo : WheelGeometricDomain.Data R) :
    ¬ G.Adj h (b 2) ∧ t ≠ h ∧ ¬ G.Adj h t := by
  have hz : ¬ G.Adj h (b 2) := f.core.a.no_chord geo 1 4 (by decide) (by decide)
  have xt : ¬ G.Adj x t := f.cap.no_chord geo 0 2 (by decide) (by decide)
  refine ⟨hz,fun eq => hz (eq ▸ (f.cap.spoke 2).symm),fun ht => ?_⟩
  exact (geo.four_cycle_chord h t (b 2) x ht (f.cap.spoke 2).symm (f.cap.spoke 0)
    (f.core.a.spoke 1) (fun e => f.core.far 2 (.inr (.inr e.symm))) f.tx).elim
      hz (fun e => xt e.symm)

theorem outside [G.LocallyFinite] (geo : WheelGeometricDomain.Data R) (i : Fin 7) :
    ¬ patch x y h b (boundary b t i) := by
  have a (k : Fin 7) (ne : k ≠ 2) : ¬ patch x y h b (b k) := by
    rintro ((u|v|w)|z)
    exacts [f.core.far k (.inl u),f.core.far k (.inr (.inl v)),
      ne (f.core.distinct geo w),f.core.far k (.inr (.inr z))]
  fin_cases i
  exacts [a 6 (by decide),a 0 (by decide),a 1 (by decide),
    fun e => e.elim (fun v => v.elim f.tx (fun w => w.elim f.ty f.tz)) (f.clear geo).2.1,
    a 3 (by decide),a 4 (by decide),a 5 (by decide)]

theorem distinct [G.LocallyFinite] (geo : WheelGeometricDomain.Data R) :
    Function.Injective (boundary b t) := by
  let d : Fin 7 → Fin 7 := ![6,0,1,2,3,4,5]
  have at₁ (i : Fin 7) (ne : i ≠ 3) : boundary b t i = b (d i) := by
    fin_cases i <;> first | rfl | contradiction
  have other (i : Fin 7) (ne : i ≠ 3) : boundary b t i ≠ t := by
    have out (j : Fin 6) : Triangle.third x y b j ≠ t :=
      fun e => (f.clear geo).2.2 (e ▸ f.core.c.spoke j)
    have mid (j : Fin 5) (k : j ≠ 2) : tail x y b t j ≠ t :=
      fun e => k (f.cap.dist e)
    fin_cases i
    exacts [out 4,out 5,mid 1 (by decide),(ne rfl).elim,mid 3 (by decide),out 2,out 3]
  intro i j eq
  by_cases a : i = 3
  · subst i
    exact (Classical.byContradiction fun k => other j (Ne.symm k) eq.symm)
  by_cases c : j = 3
  · subst j
    exact (other i a eq).elim
  rw [at₁ _ a,at₁ _ c] at eq
  have inj : ∀ i j, d i = d j → i = j := by unfold d; decide +kernel
  exact inj i j (f.core.distinct geo eq)

end Rows

end
end FourColor.Augment.Local.Port.Dual.Moment.Trinity
