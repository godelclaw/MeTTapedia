import MettapediaFourColor.LocalPortSlopeSix

/-!
# A second hexagon forces the counts to grow
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts PlanarCuts.Measure
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {x y h r s : V} {b : Fin 7 → V}

variable [G.LocallyFinite] {S : V → Prop} {P : (V → Ink) → Prop}

def Disks (R : Data G) : Prop :=
  ∀ ⦃x y h b r s⦄, Rows R x y h b r s →
    PlanarCuts (erase G (patch x y h b)) (boundary b r s)

/-- T is the opening count at yh. After the first increase on hj the
next step turns either towards u on the pentagon or out to k.
The two tests of strictness come from different edges of the first hexagon. -/
structure Growth (X : V → V → ℤ) (y h : V) (b : Fin 7 → V) (r s : V) : Prop where
  base : 0 ≤ X h (b 6)
  first : 2 * X h (b 4) = 2 * X h y + X h (b 6)
  complement : X h (b 5) + X h (b 6) = 2 * X h y
  inward : X h (b 4) ≤ X (b 4) (b 3)
  strict : 0 < X h (b 5) → X h (b 4) < X (b 4) (b 3)
  outward : 2 * (X (b 4) (b 5) + X (b 4) (b 3)) = 3 * (X h y + X h (b 4))
  lower : 4 * X h y + X h (b 6) ≤ 4 * X (b 4) (b 5)
  upper : X (b 4) (b 3) ≤ X h (b 4) + X h y
  bridge : 4 * (X (b 4) (b 5) - X h (b 5) + X (b 4) (b 3) - X h (b 4)) =
    5 * X h (b 6)
  next : 2 * X (b 4) r + 3 * X h (b 4) + X h y = 4 * X (b 4) (b 3)
  lateral : X (b 4) s + X (b 4) (b 3) = X (b 4) (b 5) + X h (b 4)

section Count
variable [Fintype V] [DecidableEq V]

theorem growth (cuts : Disks R) (blocked : Triple.Blocked R S P) (f : Rows R x y h b r s)
    (sx : S x) (sy : S y) (sh : S h) (sj : S (b 4)) : Growth (count P G) y h b r s := by
  have st : Stable (flat G x y h b) P := by
    rw [flat_eq]
    apply Triple.restrict blocked.stable
    rintro _ ((rfl|rfl|rfl)|rfl)
    exacts [sx, sy, sh, sj]
  have disk : PlanarCuts (flat G x y h b) (rim b r s) := by
    rw [turn, flat_eq]
    exact PlanarCuts.reverse (cuts f)
  obtain ⟨alt, back⟩ := f.projected blocked.atlas.geo st disk blocked.no
  obtain ⟨a, c, m⟩ := f.readings_near blocked sx sy sh
  obtain ⟨u, v, w, d, e, nw, ne, sum, far, read⟩ := f.readings_far blocked sj
  have zero : v = 0 := (congrFun far 5).symm.trans alt
  subst v
  have lift (z : w = 0) : c = 0 := by
    subst w
    have q := back (congrFun far 7) ((congrFun far 10).trans (show (0:ℤ)+0 = 0 by rfl))
      (congrFun far 13)
    exact (congrFun m.rim 9).symm.trans q
  have eq : count P G (b 4) y = count P G h y := by
    rw [symmetric _ _ _ y, symmetric _ _ h y]
    exact (f.core.b'.add 4).five_counts blocked.atlas.geo.triangular
      (blocked.atlas.five (f.core.b'.add 4)) (blocked.at_one sy) blocked.no
  have hy := m.y1
  have hj := m.j2
  have hk := m.k3
  have hl := m.l4
  have jy : 4 * count P G (b 4) y = 3 * (0+w+e) := read 0
  have jh : 4 * count P G (b 4) h = 3 * (u+0+d) := read 1
  rw [symmetric] at jh
  have jk : 4 * count P G (b 4) (b 5) = 3 * (u+w+e) := read 2
  have jr : 4 * count P G (b 4) r = 3 * (0+w+d) := read 3
  have js : 4 * count P G (b 4) s = 3 * (u+0+e) := read 4
  have ju : 4 * count P G (b 4) (b 3) = 3 * (u+w+d) := read 5
  have good := m.left
  constructor <;> omega

end Count

theorem Growth.progress {X : V → V → ℤ} (m : Growth X y h b r s)
    (pos : 0 < X h y) : X h y < X (b 4) (b 3) := by
  have := m.base
  have := m.first
  have := m.inward
  have := m.complement
  have := m.strict
  omega

theorem Growth.spread {X : V → V → ℤ} (m : Growth X y h b r s)
    (pos : 0 < X h (b 6)) : X h y < X (b 4) (b 5) := by
  have := m.lower
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
