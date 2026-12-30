import MettapediaFourColor.LocalPortHalfRealize
import MettapediaFourColor.LocalPortSlopeLaw
/-!
# The exact half-step law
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

/-- Ratios use the same exterior throughout. No count is cancelled,
so the conclusions apply even when some populations are zero. -/
structure Profile (X : V → V → ℤ) (y h : V) (b : Fin 7 → V) (r s : V) : Prop where
  weak : X h y ≤ X h (b 4)
  both : X h (b 4) ≤ 2 * X h y
  inward : 2 * X (b 4) (b 3) = 2 * X h (b 4) + X h y
  outward : 2 * X (b 4) (b 5) = 2 * X h y + X h (b 4)
  lateral : 2 * X (b 4) r = X h y + X h (b 4)
  same : X (b 4) s = X (b 4) r
  entry : 2 * X h (b 4) = 2 * X h y + X h (b 6)

section Count
variable [Fintype V] [DecidableEq V]

theorem profile (cuts : Disks R) (blocked : Triple.Blocked R S P) (f : Rows R x y h b r s)
    (sx : S x) (sy : S y) (sh : S h) (sj : S (b 4)) : Profile (count P G) y h b r s := by
  have st : Stable (flat G x y h b) P := by
    rw [flat_eq]
    apply Triple.restrict blocked.stable
    rintro _ ((rfl|rfl|rfl)|rfl)
    exacts [sx, sy, sh, sj]
  have disk : PlanarCuts (flat G x y h b) (rim b r s) := by
    rw [turn, flat_eq]
    exact PlanarCuts.reverse (cuts f)
  obtain ⟨alt, _⟩ := f.projected blocked.atlas.geo st disk blocked.no
  obtain ⟨a, c, m⟩ := f.readings_near blocked sx sy sh
  obtain ⟨u, v, w, d, e, nw, ne, sum, far, read⟩ := f.readings_far blocked sj
  have zero : v = 0 := (congrFun far 5).symm.trans alt
  subst v
  have base : Six.frequency (slice (erase G (· = b 4)) P) (other y h b r s) 2 = 0 :=
    congrFun far 2
  have shift := f.equal_slots blocked.atlas.geo st disk m blocked.no base
  rw [far] at shift
  change d = u+0 at shift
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
  have right := m.right
  constructor <;> omega

end Count


namespace Profile
variable {X : V → V → ℤ}

theorem exits (p : Profile X y h b r s) (pos : 0 < X h y) :
    3 * X h y ≤ 2 * X (b 4) (b 3) ∧ 3 * X h y ≤ 2 * X (b 4) (b 5) ∧
    X (b 4) r < X (b 4) (b 5) ∧ X (b 4) s < X (b 4) (b 3) := by
  obtain ⟨_, _, _, _, _, _, _⟩ := p
  omega

theorem middle (p : Profile X y h b r s) (pos : 0 < X h (b 6)) :
    X h y < X (b 4) r ∧ X h y < X (b 4) s := by
  obtain ⟨_, _, _, _, _, _, _⟩ := p
  omega

end Profile
end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
