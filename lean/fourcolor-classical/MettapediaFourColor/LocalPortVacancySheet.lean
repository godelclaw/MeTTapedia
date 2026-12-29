import MettapediaFourColor.LocalPortVacancyJoint

/-!
# Travel through an unrestricted region of triangles

An edge of the region can be reached from the starting edge by
turning it around or passing to another side of a triangle. There
is no bound on the number, order, width or branching of the triangles.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

variable {a b v w : W}

inductive Sheet (G : SimpleGraph W) (s : Finset W) (x y : W) : W → W → Prop
  | start : Sheet G s x y x y
  | swap {i j : W} : Sheet G s x y i j → Sheet G s x y j i
  | turn {i j k : W} : Sheet G s x y i j → k ∈ s → G.Adj i k → G.Adj j k →
      Sheet G s x y i k

theorem Sheet.compose (e : Sheet G s x y a b) (f : Sheet G s a b v w) : Sheet G s x y v w := by
  induction f with
  | start => exact e
  | swap _ ih => exact ih.swap
  | turn _ m l r ih => exact ih.turn m l r

theorem Sheet.valid (e : Sheet G s x y v w) (mx : x ∈ s) (my : y ∈ s)
    (xy : G.Adj x y) : v ∈ s ∧ w ∈ s ∧ G.Adj v w := by
  induction e with
  | start => exact ⟨mx,my,xy⟩
  | swap _ ih => exact ⟨ih.2.1,ih.1,ih.2.2.symm⟩
  | turn _ m l _ ih => exact ⟨ih.1,m,l⟩

theorem Sheet.reverse (e : Sheet G s x y v w) (mx : x ∈ s) (my : y ∈ s)
    (xy : G.Adj x y) : Sheet G s v w x y := by
  induction e with
  | start => exact .start
  | swap _ ih => exact (Sheet.swap .start).compose ih
  | turn a _ _ r ih =>
    obtain ⟨_,m,h⟩ := a.valid mx my xy
    exact (Sheet.turn .start m h r.symm).compose ih

def Spanned (G : SimpleGraph W) (s : Finset W) (x y : W) :=
  ∀ v ∈ s, ∃ w, Sheet G s x y v w

theorem Spanned.change (sp : Spanned G s x y) (e : Sheet G s x y a b)
    (mx : x ∈ s) (my : y ∈ s) (xy : G.Adj x y) : Spanned G s a b := by
  intro v m
  obtain ⟨w,t⟩ := sp v m
  exact ⟨w,(e.reverse mx my xy).compose t⟩

variable [G.LocallyFinite] [DecidableEq W]

def Low (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) :=
  ∀ i ∈ s, G.degree i = 5 ∨ G.degree i = 6

theorem Sheet.pulls (e : Sheet G s x y v w) (low : Low G s)
    (mx : x ∈ s) (my : y ∈ s) (xy : G.Adj x y) :
    Pull G s {x,y} v ∧ Pull G s {x,y} w := by
  induction e with
  | start => exact ⟨.root (by simp),.root (by simp)⟩
  | swap _ ih => exact ih.symm
  | turn a m l r ih =>
    obtain ⟨mi,mj,h⟩ := a.valid mx my xy
    refine ⟨ih.1,?_⟩
    rcases low _ m with five|six
    · exact .five five l.symm mi ih.1
    exact .six six l.symm r.symm h.ne mi mj ih.1 ih.2

theorem Spanned.pulls (e : Spanned G s x y) (low : Low G s)
    (mx : x ∈ s) (my : y ∈ s) (xy : G.Adj x y) :
    ∀ v ∈ s, Pull G s {x,y} v := by
  intro v mv
  obtain ⟨w,f⟩ := e v mv
  exact (f.pulls low mx my xy).1

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
