import MettapediaFourColor.LocalPortTrinityFrequency
import MettapediaFourColor.LocalPortBlinkSlack
import MettapediaFourColor.LocalPortTripleLead

/-!
# One weight through the middle and three halves at both flanks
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

variable [G.LocallyFinite] {S : V → Prop} {P : (V → Ink) → Prop}

def Disks (R : Data G) : Prop :=
  ∀ ⦃x y h b t⦄, Rows R x y h b t →
    PlanarCuts (erase G (patch x y h b)) (boundary b t)

/-- On every hexagon incident with a pentagonal triangle, read its spokes
starting with the two edges meeting the triangle. -/
def Proportions (R : Data G) (X : V → V → ℤ) : Prop :=
  ∀ ⦃x y h b⦄, Triangle.Rows R x y h b → G.degree (b 2) = 5 →
    X h y = X h x ∧ 2 * X h (b 4) = 3 * X h x ∧ X h (b 5) = X h x ∧
      X h (b 6) = X h x ∧ 2 * X h (b 0) = 3 * X h x

variable [Fintype V] [DecidableEq V]

open Vertex.Tally.Blink (populations)

theorem split (cuts : Disks R) (blocked : Triple.Blocked R S P) (f : Triangle.Rows R x y h b)
    (deg : G.degree (b 2) = 5) (sx : S x) (sy : S y) (sz : S (b 2)) (sh : S h) :
    count P G h y = count P G h x ∧ 2 * count P G h (b 4) = 3 * count P G h x ∧
      count P G h (b 5) = count P G h x ∧ count P G h (b 6) = count P G h x ∧
        2 * count P G h (b 0) = 3 * count P G h x := by
  obtain ⟨t,g⟩ := grow blocked.atlas.geo f deg
  have st : Stable (flat G x y h b) P := by
    rw [flat_eq]
    apply Triple.restrict blocked.stable
    rintro _ ((rfl|rfl|rfl)|rfl)
    exacts [sx,sy,sz,sh]
  have sub : Stable (erase G (Triangle.inside x y h)) P := by
    apply Triple.restrict blocked.stable
    rintro _ (rfl|rfl|rfl)
    exacts [sx,sy,sh]
  have same := g.symmetric blocked.atlas.geo st (cuts g) blocked.no
  obtain ⟨a,c,m⟩ := populations blocked.atlas.geo f (blocked.atlas.five f.a)
    (blocked.atlas.five f.b') (blocked.atlas.six f.c) sub blocked.no
  have eq : a + 0 = 0 + c := (congrFun m.rim 17).symm.trans (same.trans (congrFun m.rim 10))
  have x₀ := m.x0
  have y₁ := m.y1
  have j := m.j2
  have k := m.k3
  have l := m.l4
  have r := m.m5
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem locked (atlas : Triple.Atlas R) (cuts : Disks R) (no : ∀ p, ¬Vertex.Proper G p) :
    Proportions R (mass G) := by
  intro x y h b f deg
  have blocked : Triple.Blocked R (fun _ => True) (fun _ => True) :=
    ⟨atlas,.all _,fun p _ => no p⟩
  simpa only [count_all] using split cuts blocked f deg trivial trivial trivial trivial

end
end FourColor.Augment.Local.Port.Dual.Moment.Trinity
