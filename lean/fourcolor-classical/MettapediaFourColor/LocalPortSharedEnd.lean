import MettapediaFourColor.LocalPortReady

/-!
# Multiplicities at a confined octagon or nonagon

Fix all the common protected readings of the initial colouring. On
the octagon 36 of every 100 exterior colourings admit reinsertion
at the first shared end. Four admit either choice of end, using the
very same exterior. These are two alternative four-port fields.
On the nonagon the single available opening admits 36 in 100.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

open RimWord

variable {k : ℕ} [NeZero k] {d : Fin k → G.Dart} {a : Ink} {i j : Fin k}

open PlanarCuts PlanarCuts.Windows

namespace Cycle

variable {v : Fin 8 → G.Dart} {w : Fin 9 → G.Dart}

def eightSet (D : Data G) (u : Face D) (p : Face D → Ink) (v : Fin 8 → G.Dart) :=
  sector (disk D u) p (outer D ∘ v) eightWindows

def nineSet (D : Data G) (u : Face D) (p : Face D → Ink) (w : Fin 9 → G.Dart) :=
  sector (disk D u) p (outer D ∘ w) nineWindows

include sphere

theorem eight_count (g : Geometry G) (c : Cycle D u v) (start : Model D u p m f)
    (small : ∀ i, Access D u m f (v i) → i = 0 ∨ i = 4) :
    ∃ n : ℕ, 0 < n ∧ (eightSet D u p v).card = 100 * n ∧
      ((eightSet D u p v).filter (ready D u m f (v 0))).card = 36 * n :=
  (eight_pair sphere g c start small).first (by decide +kernel) (x := 0)
    (by decide +kernel) _ fun _ h => ready_iff sphere g c start (Windows.inside.mp h).1

theorem eight_joint (g : Geometry G) (c : Cycle D u v) (start : Model D u p m f)
    (small : ∀ i, Access D u m f (v i) → i = 0 ∨ i = 4) :
    ∃ n : ℕ, 0 < n ∧ (eightSet D u p v).card = 100 * n ∧
      ((eightSet D u p v).filter fun q =>
        ready D u m f (v 0) q ∧ ready D u m f (v 4) q).card = 4 * n :=
  (eight_pair sphere g c start small).both (by decide +kernel) (x := 0) (y := 4)
    (by decide +kernel) (by decide +kernel) _ _
    (fun _ h => ready_iff sphere g c start (Windows.inside.mp h).1)
    (fun _ h => ready_iff sphere g c start (Windows.inside.mp h).1)

theorem nine_count (g : Geometry G) (c : Cycle D u w) (start : Model D u p m f)
    (small : ∀ i, Access D u m f (w i) → i = 0) :
    ∃ n : ℕ, 0 < n ∧ (nineSet D u p w).card = 100 * n ∧
      ((nineSet D u p w).filter (ready D u m f (w 0))).card = 36 * n :=
  (nine_pair sphere g c start small).first (by decide +kernel) (x := 0)
    (by decide +kernel) _ fun _ h => ready_iff sphere g c start (Windows.inside.mp h).1

theorem eight_choice (g : Geometry G) (c : Cycle D u v) (start : Model D u p m f)
    (small : ∀ i, Access D u m f (v i) → i = 0 ∨ i = 4) :
    ∃ q, Vertex.Route (disk D u) p q ∧ Fixed (outer D ∘ v) eightWindows p q ∧
      ready D u m f (v 0) q ∧ ready D u m f (v 4) q := by
  obtain ⟨n,pos,_,cnt⟩ := eight_joint sphere g c start small
  obtain ⟨q,h⟩ := Finset.card_pos.mp (cnt.symm ▸ Nat.mul_pos (by decide : 0 < 4) pos)
  obtain ⟨mem,both⟩ := Finset.mem_filter.mp h
  exact ⟨q,(Windows.inside.mp mem).1,(Windows.inside.mp mem).2,both⟩

end Cycle

end
end FourColor.Augment.Local.Port.Dual
