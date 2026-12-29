import MettapediaFourColor.LocalPortExchangeFourWays
import MettapediaFourColor.LocalPortExchangeNative

/-!
# What all four requests must encounter in a saturated class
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

variable {z : Fin 8 → W}

/-- No choice of the set of third-colour sites can separate the two
ends of the edge, including the two singleton choices. -/
def EverySet (G : SimpleGraph W) (p : W → Ink) (z : Fin 8 → W) :=
  ∀ t k, ∀ K : W → Prop, K (hub z t) → ¬K (hub z (!t)) →
    Barrier G p (ink 3) (hue k) (hue (!k)) 0 K (hub z (!t))

/-- The order on the rim, the prepared Kempe components, the four
directed detours and all their set versions refer to the same field. -/
structure Held (G : SimpleGraph W) (z : Fin 8 → W) (p : W → Ink) : Prop where
  colours : Vertex.Proper (disk.chartGraph G z) p
  order : p ∘ z = sample
  start : Defect G (z 0) (z 1) p
  locked : Twin.Locked G (z 0) (z 1) p
  four : Four G p z
  every : EverySet G p z

variable [Finite W] (geo : WheelGeometricDomain.Data R) (h : disk.Chart R z)
include geo h

theorem held (no : ¬∃ r, Vertex.Proper G r)
    (ok : Vertex.Proper (disk.chartGraph G z) p) (e : p ∘ z = sample) :
    Held G z p := by
  have f := fault geo h ok e
  have s : Defect G (z 0) (z 1) p := ⟨f.start.trans f.finish.symm,f.only⟩
  refine ⟨ok,e,s,?_,Classical.byContradiction (fun n => no (escape geo h ok e n)),?_⟩
  · by_contra free
    obtain ⟨q,r,_⟩ := Twin.route_of_free s free
    exact no ⟨q,r⟩
  intro t k K l r
  by_contra miss
  obtain ⟨_,q,_,_,ready⟩ := (localized_iff (palette k) (either geo h ok e t).1 l r).mpr miss
  exact no ⟨q,ready.proper⟩

theorem in_class (no : ¬∃ r, Vertex.Proper G r)
    (sep : Divides (disk.chartGraph G z) (z ∘ disk.rim))
    (ok : Vertex.Proper (disk.chartGraph G z) p) :
    ∃ q, Vertex.Route (disk.chartGraph G z) p q ∧ Held G z q := by
  rcases prescribed geo h sep ok with ⟨q,_,w⟩|⟨q,r,e⟩
  · exact (no ⟨q,w⟩).elim
  exact ⟨q,r,held geo h no (Vertex.route_proper ok r) e⟩

/-- A missing detour gives a complete repair using every site
requested by the least solution, and no other site. -/
theorem patching (ok : Vertex.Proper (disk.chartGraph G z) p) (e : p ∘ z = sample)
    (t k : Bool) (n : ¬Detour G p (ink 3) (hue (!k)) 0 (hub z t) (hub z (!t))
      (z (site t k)) (z (site (!t) (!k)))) :
    let a := hue k
    let b := hue (!k)
    let o := ink 3
    let K := (· = hub z t)
    let s := send G p o a b 0 K
    Vertex.Proper G (patch G p o b s) ∧
      ∀ i, patch G p o b s i ≠ p i ↔ Support G p o b s i := by
  obtain ⟨d,ne⟩ := either geo h ok e t
  have miss := mt ((exits geo h e t k).detour_iff d ne).mp n
  have r := (delivered (palette k) d (K := (· = hub z t)) rfl (Ne.symm ne) miss).1
  exact ⟨(localize r (palette k).last d.ground).proper,fun _ => changes r (palette k).last d.ground⟩

end Double

end Star

end
end FourColor.Augment.Local.Port.Vertex.Exchange
