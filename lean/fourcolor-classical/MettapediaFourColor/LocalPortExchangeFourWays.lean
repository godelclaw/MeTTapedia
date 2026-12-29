import MettapediaFourColor.LocalPortExchangeDetour
import MettapediaFourColor.LocalPortExchangeSample

/-!
# Four simultaneous tests with the same six-site boundary
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace Star
open Port.Dual Dual.Moment Wheel Wheel.Parallel Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Fin.NatCast Height.Flood EvenWheelBoundaryReading
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

namespace Double
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {p q : W → Ink} {x y i j : W} {a b c : Ink}

open Crown (ink)

/-- On each side t, the two nonshared rim sites carry 1 and 2. -/
def side (t : Bool) : Fin 2 := if t then 1 else 0
def site (t k : Bool) : Fin 8 := if t then (if k then 7 else 6) else (if k then 4 else 3)
def hue (k : Bool) := if k then ink 2 else ink 1

theorem palette (k : Bool) : Palette (ink 3) (hue k) (hue (!k)) 0 := by
  cases k <;> constructor <;> decide +kernel

theorem rows (t k : Bool) :
    disk.AtCell (side t) (site t k) ∧ sample (site t k) = hue k ∧
    ∀ i, sample (disk.tip (side t) i) = hue k → disk.tip (side t) i = site t k := by
  revert t k
  decide +kernel

def hub (z : Fin 8 → W) (t : Bool) := z (disk.base (side t))

variable [Finite W] (geo : WheelGeometricDomain.Data R) {z : Fin 8 → W} (h : disk.Chart R z)
include geo h

theorem opposite (t k : Bool) : ¬G.Adj (z (site t k)) (z (site (!t) (!k))) := by
  have bend : ∀ t k,
      disk.Bend (side t) (site t k) (disk.base (side (!t))) ∧
      disk.Bend (side (!t)) (disk.base (side t)) (site (!t) (!k)) := by decide +kernel
  obtain ⟨l,r⟩ := bend t k
  intro adj
  have a := (distinct geo h).ne l.2.2.1
  have b := (distinct geo h).ne r.2.2.1
  exact (geo.four_cycle_chord _ _ _ _ (h.adj l.1).symm (h.adj l.2.1)
    (h.adj r.2.1) adj.symm a b).elim (h.no_chord geo l) (h.no_chord geo r)

theorem portal (e : p ∘ z = sample) (t k : Bool) {i : W} (m : G.Adj (hub z t) i)
    (col : p i = hue k) : i = z (site t k) := by
  obtain ⟨j,rfl⟩ := h.cover geo (c := side t) m
  exact congrArg z ((rows t k).2.2 j ((congrFun e _).symm.trans col))

theorem exits (e : p ∘ z = sample) (t k : Bool) :
    Exits G p (hub z t) (hub z (!t)) (z (site t k)) (z (site (!t) (!k))) (hue k) (hue (!k)) :=
  ⟨h.adj (rows t k).1,h.adj (rows (!t) (!k)).1,
    (congrFun e _).trans (rows t k).2.1,(congrFun e _).trans (rows (!t) (!k)).2.1,
    fun _ => portal geo h e t k,fun _ => portal geo h e (!t) (!k),opposite geo h t k⟩

theorem either (ok : Vertex.Proper (disk.chartGraph G z) p) (e : p ∘ z = sample)
    (t : Bool) : Fault G p (ink 3) (hub z t) (hub z (!t)) ∧ hub z t ≠ hub z (!t) := by
  have u := fault geo h ok e
  have ne : z 0 ≠ z 1 := (distinct geo h).ne (by decide)
  cases t
  · exact ⟨u,ne⟩
  exact ⟨⟨u.finish,u.start,fun _ _ d k => Or.symm (u.only d k)⟩,ne.symm⟩

def Four (G : SimpleGraph W) (p : W → Ink) (z : Fin 8 → W) :=
  ∀ t k, Detour G p (ink 3) (hue (!k)) 0 (hub z t) (hub z (!t))
    (z (site t k)) (z (site (!t) (!k)))

theorem escape (ok : Vertex.Proper (disk.chartGraph G z) p) (e : p ∘ z = sample)
    (miss : ¬Four G p z) : ∃ q, Vertex.Proper G q := by
  unfold Four at miss
  push Not at miss
  obtain ⟨t,k,n⟩ := miss
  obtain ⟨d,ne⟩ := either geo h ok e t
  obtain ⟨_,q,_,_,ready⟩ := ((exits geo h e t k).repair d ne (palette k)).mpr n
  exact ⟨q,ready.proper⟩

end Double

end Star

end
end FourColor.Augment.Local.Port.Vertex.Exchange
