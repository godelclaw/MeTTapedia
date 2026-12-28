import MettapediaFourColor.LocalPortContourTransition

/-!
# Realize all compatible requests by a single vertex potential
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
namespace Contour
open Moment.Chamber.Layer
variable {W : Type} {H : SimpleGraph W} {s : W → F2} {x y u v : W}
  {ask : W → W → F2 → Prop} {a b : F2}

theorem adjacent (e : H.Adj x y) (sxy : s x = s y) : Same H s x y :=
  (show (graph H s).Adj x y from ⟨e,sxy⟩).reachable

variable (rev : ∀ ⦃x y a⦄, ask x y a → ask y x a)
include rev

theorem tag_symm (s : W → F2) (H : SimpleGraph W) (x y : W) :
    tag H s ask x y = tag H s ask y x := by
  have one (i j) : (∃ u v, Same H s i u ∧ Same H s j v ∧ ask u v 1) →
      ∃ u v, Same H s j u ∧ Same H s i v ∧ ask u v 1 := by
    rintro ⟨u,v,l,r,h⟩
    exact ⟨v,u,r,l,rev h⟩
  unfold tag
  rw [propext (Iff.intro (one x y) (one y x))]

theorem Agrees.flat (c : Agrees H s ask) : Flat H (tag H s ask) := by
  intro i j k ij jk ki
  have step (x y z : W) (h : Same H s x y) : tag H s ask x y = 0 ∧
      tag H s ask y z = tag H s ask z x :=
    ⟨c.zero h, (tag_slide h.symm Reachable.rfl).trans (tag_symm rev s H x z)⟩
  rcases (show ∀ x y z : F2, x = y ∨ y = z ∨ z = x by decide +kernel)
    (s i) (s j) (s k) with l|m|n
  · obtain ⟨u,v⟩ := step _ _ k (adjacent ij l)
    rw [u,v]
    exact (show ∀ x : F2, 0 + (x+x) = 0 by decide +kernel) _
  · obtain ⟨u,v⟩ := step _ _ i (adjacent jk m)
    rw [u,v]
    exact (show ∀ x : F2, x + (0+x) = 0 by decide +kernel) _
  obtain ⟨u,v⟩ := step _ _ j (adjacent ki n)
  rw [u,v]
  exact (show ∀ x : F2, x + (x+0) = 0 by decide +kernel) _

/-- An arbitrary number of edge requests can be solved simultaneously.
Only conflicts between requests on the very same interface matter. -/
theorem supply_iff (disk : Integrates H) (edge : ∀ ⦃x y a⦄, ask x y a → H.Adj x y) :
    Supply H s ask ↔ Agrees H s ask := by
  refine ⟨Supply.agrees,fun c => ?_⟩
  obtain ⟨t,h⟩ := disk _ (tag_symm rev s H) (c.flat rev)
  refine ⟨t,?_,fun _ _ _ a => (h (edge a)).trans (c.read a)⟩
  intro i j near
  unfold Same at near
  rw [reachable_iff_reflTransGen] at near
  induction near with
  | refl => rfl
  | tail _ e ih =>
    apply ih.trans
    have eq := (h e.1).trans (c.zero e.reachable)
    exact (show ∀ x y : F2, x+y = 0 → x = y by decide +kernel) _ _ eq

end Contour
end
end FourColor.Augment.Local.Port.Dual
