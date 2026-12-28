import MettapediaFourColor.LocalPortContourDisk
import MettapediaFourColor.LocalPortBatchRound

/-!
# Independent binary transitions across region interfaces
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

/-- A region is a connected component of one side of the binary cut. -/
abbrev Same (H : SimpleGraph W) (s : W → F2) (x y : W) :=
  (graph H s).Reachable x y

structure Agrees (H : SimpleGraph W) (s : W → F2) (ask : W → W → F2 → Prop) : Prop where
  internal : ∀ ⦃x y a⦄, Same H s x y → ask x y a → a = 0
  parallel : ∀ ⦃x y u v a b⦄, Same H s x u → Same H s y v →
    ask x y a → ask u v b → a = b

def Supply (H : SimpleGraph W) (s : W → F2) (ask : W → W → F2 → Prop) :=
  ∃ t : W → F2, (∀ ⦃x y⦄, Same H s x y → t x = t y) ∧
    ∀ ⦃x y a⦄, ask x y a → t x + t y = a

theorem Supply.agrees (h : Supply H s ask) : Agrees H s ask := by
  obtain ⟨t,c,f⟩ := h
  constructor
  · intro x y a m r
    rw [← f r,c m]
    exact (show ∀ x : F2, x+x = 0 by decide +kernel) _
  intro x y u v a b p q e d
  rw [← f e,← f d,c p,c q]

/-- Set unrequested transitions to zero. -/
def tag (H : SimpleGraph W) (s : W → F2) (ask : W → W → F2 → Prop) (x y : W) : F2 :=
  if ∃ u v, Same H s x u ∧ Same H s y v ∧ ask u v 1 then 1 else 0

theorem tag_slide (p : Same H s x u) (q : Same H s y v) :
    tag H s ask x y = tag H s ask u v := by
  unfold tag
  have move (a : W) : Same H s x a ↔ Same H s u a :=
    ⟨fun h => p.symm.trans h,fun h => p.trans h⟩
  have move' (a : W) : Same H s y a ↔ Same H s v a :=
    ⟨fun h => q.symm.trans h,fun h => q.trans h⟩
  simp only [move,move']

theorem Agrees.zero (c : Agrees H s ask) (p : Same H s x y) : tag H s ask x y = 0 := by
  apply ite_eq_right
  rintro ⟨u,v,l,r,h⟩
  exact one_ne_zero (c.internal (l.symm.trans (p.trans r)) h)

theorem Agrees.read (c : Agrees H s ask) (e : ask x y a) : tag H s ask x y = a := by
  unfold tag
  split
  · rename_i h
    obtain ⟨u,v,l,r,b⟩ := h
    exact (c.parallel l r e b).symm
  rename_i h
  exact (show ∀ a : F2, a ≠ 1 → 0 = a by decide +kernel) a
    (fun z => h ⟨x,y,Reachable.rfl,Reachable.rfl,z ▸ e⟩)

end Contour
end
end FourColor.Augment.Local.Port.Dual
