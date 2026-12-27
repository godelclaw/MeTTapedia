import MettapediaFourColor.LocalPortHeightBalance

/-!
# A test using only edge sets and odd paths

For m marked edges use at least 2m−2 edge-disjoint odd paths in the
unmarked graph. Each path joins two ends of marks. A vertex may be
an endpoint of several paths. No edge colours are prescribed.
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Fence
open Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraphDartRotation GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided GoertzelV24FaceDualConnectedness
open GoertzelV24RotationTaitPotential
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G C : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {x y i j : V} {n d : ℕ} {a : Ink} {f q : Sym2 V → Ink}

structure Lines (G C : SimpleGraph V) (n : ℕ) where
  start : Fin n → V
  stop : Fin n → V
  left : ∀ i, ¬ Free C (start i)
  right : ∀ i, ¬ Free C (stop i)
  track : Fin n → SimpleGraph V
  within : ∀ i, track i ≤ G \ C
  path : ∀ i, (track i).Walk (start i) (stop i)
  parity : ∀ i, (path i).length % 2 = 1
  apart : ∀ i j x y, (track i).Adj x y → (track j).Adj x y → i = j

variable {p : V → F2}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem different {H : SimpleGraph V} (sub : H ≤ G \ req G p) (t : H.Walk x y) :
    t.length % 2 = 1 ↔ p x ≠ p y := by
  induction t with
  | nil => simp
  | @cons i j k e l ih =>
    have ne : p i ≠ p j := fun z => (sub e).2 ⟨(sub e).1,z⟩
    rw [SimpleGraph.Walk.length_cons]
    have b := (show ∀ x y z : F2, x ≠ y → (x ≠ z ↔ ¬y ≠ z) by decide +kernel)
      _ _ (p k) ne
    rw [b,← ih]
    omega

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Lines.bundle (l : Lines G (req G p) n) : Nonempty (Bundle G p n) := by
  have t (i) : p (l.start i) ≠ p (l.stop i) :=
    (different (l.within i) (l.path i)).mp (l.parity i)
  refine ⟨⟨fun i => if p (l.start i) = 0 then l.start i else l.stop i,
    fun i => if p (l.start i) = 0 then l.stop i else l.start i,?_,?_,
    l.track,fun i => (l.within i).trans sdiff_le,?_,l.apart⟩⟩
  · intro i
    split
    next h => exact pin_iff.mpr ⟨h,fun f => l.left i (avail.mp f)⟩
    next h =>
      have u := (show ∀ x y : F2, x ≠ y → x ≠ 0 → y = 0 by decide +kernel) _ _ (t i) h
      exact pin_iff.mpr ⟨u,fun f => l.right i (avail.mp f)⟩
  · intro i
    have one := (show ∀ x : F2, x ≠ 0 → x = 1 by decide +kernel)
    split
    next h => exact pin_iff.mpr ⟨one _ (fun z => t i (h.trans z.symm)),
      fun f => l.right i (avail.mp f)⟩
    next h => exact pin_iff.mpr ⟨one _ h,fun f => l.left i (avail.mp f)⟩
  intro i
  have r : (l.track i).Reachable (l.start i) (l.stop i) := ⟨l.path i⟩
  split
  · exact r
  exact r.symm

theorem Lines.wide (l : Lines G (req G p) n) (g : Geometry G)
    (h : Good G p) (many : 2 * size (req G p) ≤ n + 2) : Wide G p := by
  obtain ⟨b⟩ := l.bundle
  have low (a) : size (req G p) ≤ (pins G p a).card + 1 := by
    have t := b.width (pin_wall G p a)
    rw [pin_width g h] at t
    omega
  apply b.fill g h
  intro a
  rw [balanced g h low a]
  exact many

end Fence

end
end FourColor.Augment.Local.Port.Height
