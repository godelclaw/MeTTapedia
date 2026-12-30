import MettapediaFourColor.LocalPortRollingChain

/-!
# The reversible walk on ordered triangular faces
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

/-- Ordered triangular faces keep both the travel direction and the side. -/
@[ext] structure Flag (G : SimpleGraph W) where
  x : W
  y : W
  z : W
  xy : G.Adj x y
  xz : G.Adj x z
  yz : G.Adj y z

namespace Flag

instance (G : SimpleGraph W) : Finite (Flag G) :=
  Finite.of_injective (fun t => (t.x, t.y, t.z)) (by
    intro t u e
    simp only [Prod.mk.injEq] at e
    exact Flag.ext e.1 e.2.1 e.2.2)

variable {t u : Flag G}

theorem extend_side (geo : WheelGeometricDomain.Data R) (h : Corner R t.z t.y t.x) :
    ∃ d, Turn G t.x t.y t.z d := by
  let k := G.degree t.z
  have min : 5 ≤ k := geo.minimum_degree _
  let : NeZero k := ⟨by omega⟩
  obtain ⟨l, row, a, b⟩ := RimAt.start (k := k) geo rfl h
  have diff : (0 : Fin k) ≠ 1+1 := by
    have e : (1 : Fin k).val = 1 := by
      change 1 % k = 1
      exact Nat.mod_eq_of_lt (by omega)
    have f : (1+1 : Fin k).val = 2 := by
      rw [Fin.val_add, e, Nat.mod_eq_of_lt (by omega)]
    exact fun eq => by have := congrArg Fin.val eq; simp only [Fin.val_zero, f] at this; omega
  refine ⟨l (1+1), t.xy, t.xz, t.yz, b ▸ row.edge geo.triangular 1, (row.order _).1, ?_⟩
  rw [← a]
  exact row.dist.ne diff

theorem extend (geo : WheelGeometricDomain.Data R) (t : Flag G) :
    ∃ d, Turn G t.x t.y t.z d := by
  rcases geo.triangle_facial t.z t.y t.x t.yz.symm t.xy.symm t.xz with h|h
  · exact extend_side geo h
  exact extend_side (reflect_geo geo) (reflect_corner.mpr h)

def step (geo : WheelGeometricDomain.Data R) (t : Flag G) : Flag G :=
  ⟨t.y, t.z, (t.extend geo).choose, t.yz, (t.extend geo).choose_spec.bd,
    (t.extend geo).choose_spec.cd⟩

theorem turn (geo : WheelGeometricDomain.Data R) (t : Flag G) :
    Turn G t.x t.y t.z (step geo t).z := (t.extend geo).choose_spec

theorem back (geo : WheelGeometricDomain.Data R) (t : Flag G) :
    (step geo t).x = t.y ∧ (step geo t).y = t.z ∧
    t.x = other G (step geo t).x (step geo t).y (step geo t).z := by
  have f := turn geo t
  exact ⟨rfl, rfl, eq_other geo t.yz f.bd f.cd t.xy.symm t.xz.symm f.ne.symm⟩

theorem inj (geo : WheelGeometricDomain.Data R) : Function.Injective (step geo) := by
  intro t u same
  obtain ⟨a, b, c⟩ := back geo t
  obtain ⟨d, e, f⟩ := back geo u
  rw [same] at a b c
  exact Flag.ext (c.trans f.symm) (a.symm.trans d) (b.symm.trans e)

end Flag

end
end FourColor.Augment.Local.Port.Dual.Rolling
