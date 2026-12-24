import MettapediaFourColor.LocalPortRibbonRead
import MettapediaFourColor.LocalPortSpacedRule

/-!
# An even wheel with a single unmatched five

The geometric input is an ordered degree list. It determines
the simultaneous contraction and the opening turn. The exterior
determines which whole components are available to exchange.
-/
namespace FourColor.Augment.Local.Port.Wheel.Ribbon
open Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {n k : ℕ} [NeZero k]
open Fin.NatCast
open EvenWheelBoundaryReading (Index)

theorem strategy_from {L : Layout n k} {T : Set (Fin k)} {r : ℕ → Fin k}
    (b : Arch L T r) (repair : ∀ w, Named w → Layout.Takes T w 0 → Reaches L.Ready w) :
    L.Strategy T := by
  intro w ok a entry W _ H z ring p good e
  have ab : w 1 ≠ a := mt (entry 1).mp b.marks.2.1
  have ac : w 2 ≠ a := mt (entry 2).mp b.marks.2.2.1
  have bc : w 1 ≠ w 2 := by simpa only [one_add_one_eq_two] using ok 1
  let f := relabel a (w 1) (w 2)
  obtain ⟨zero,one,two,inj⟩ := labels a (w 1) (w 2) ab ac bc
  have ports : Layout.Takes T (f ∘ w) 0 :=
    fun j => (show f (w j) = 0 ↔ w j = a by rw [← zero]; exact inj _ _).trans (entry j)
  have read : Named (f ∘ w) :=
    ⟨b.length,(ports 0).mpr b.marks.1,one,two,(ports 3).mpr b.marks.2.2.2⟩
  have path := naming good a (w 1) (w 2)
  obtain ⟨q,last,h⟩ := repair _ read ports ring _ (Vertex.route_proper good path)
    (congrArg (f ∘ ·) e)
  exact ⟨q,path.trans last,h⟩

theorem strategy {L : Layout n k} {T : Set (Fin k)} {r : ℕ → Fin k}
    (b : Band L T r) : L.Strategy T :=
  strategy_from b.toArch fun _ => solve b

theorem strategy_break {L : Layout n k} {T : Set (Fin k)} {r : ℕ → Fin k}
    (b : Arch L T r)
    (escape : ∀ w, Named w → Layout.Takes T w 0 → SingleBreak (n + 3) (w ∘ r) →
      Reaches L.Ready w) : L.Strategy T := by
  apply strategy_from b
  intro w p e
  by_cases h : SingleBreak (n + 3) (w ∘ r)
  · exact escape w p e h
  exact solve_regular b p e h

end
end FourColor.Augment.Local.Port.Wheel.Ribbon

namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion
open MinimalExceptionalEmbedding (rotation)
open EvenWheelBoundaryReading (Index petal)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance ribbonRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance ribbonRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance ribbonRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance ribbonRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

theorem ribbon_rule {n k : ℕ} [NeZero k] {u : Index n → ℕ} (p : Ribbon.Profile u k)
    (d : (dualGraph A small pt).Dart)
    (degree : (dualGraph A small pt).degree d.fst = n + 5)
    (profile : ∀ i : Index n, (dualGraph A small pt).degree
      (petal (rotation (original A small pt) (native A small pt)) d (-i)) = u i + 4) :
    False :=
  spaced_rule A small pt (Row.shell u k) (Row.ordered p.fits)
    (Ribbon.spaced (Ribbon.starts p.toShape).2.2 p.odd) (Ribbon.strategy (Ribbon.read_band p))
    d degree profile

end
end FourColor.Augment.Local.Port.Wheel
