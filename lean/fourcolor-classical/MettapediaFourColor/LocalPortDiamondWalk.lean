import MettapediaFourColor.LocalPortDiamondSeam

/-!
# Growth along pentagon paths in one exterior class
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {x y h t : W} {b : Fin 8 → W} {p q : W → Ink}
variable [G.LocallyFinite] {S : W → Prop} {P : (W → Ink) → Prop}
  {r : Fin 6 → W}
variable {a c u v : W}

def Short (G : SimpleGraph W) [G.LocallyFinite] (S : W → Prop) (x : W) :=
  S x ∧ G.degree x = 5

/-- A walk along adjacent pentagons. -/
inductive Along (G : SimpleGraph W) [G.LocallyFinite] (S : W → Prop) : W → W → Prop
  | start {x : W} : Short G S x → Along G S x x
  | next {x y z : W} : Along G S x y → G.Adj y z → Short G S z → Along G S x z

theorem Along.endpoints (r : Along G S x y) : Short G S x ∧ Short G S y := by
  induction r with
  | start a => exact ⟨a,a⟩
  | next _ _ b ih => exact ⟨ih.1,b⟩

variable [Fintype W] [DecidableEq W] (d : Triple.Blocked R S P)
include d

theorem Along.equal (r : Along G S x y) (a : G.Adj x u) (b : G.Adj y v) :
    count P G x u = count P G y v := by
  induction r generalizing v with
  | start l => exact d.pentagon l.1 l.2 a b
  | next _ e l ih =>
    rw [ih e,symmetric,d.pentagon l.1 l.2 e.symm b]

variable (atlas : Atlas R)
include atlas

theorem Wing.twice {s : W} (w : Wing G S x y h t s) (a : G.Adj x u) (b : G.Adj y v) :
    2 * count P G x u ≤ count P G y v := by
  have g := (w.rise atlas.basic.geo).double atlas d
  rw [d.pentagon w.free.1 w.degrees.1 a w.first.1.symm,
      d.pentagon w.free.2.1 w.degrees.2.1 b w.last.1.symm,symmetric _ _ x h,symmetric _ _ y h]
  exact g

theorem Seam.twice (w : Seam G S x y h t) (v' : Exposed G S y)
    (a : G.Adj x u) (b : G.Adj y v) : 2 * count P G x u ≤ count P G y v := by
  obtain ⟨_,q|q⟩ := w.wing atlas.basic.geo v'
  · exact q.twice d atlas a b
  exact q.twice d atlas a b

/-- Walk on a patch of fives, then cross the hexagon pair. -/
theorem gain_count (r : Along G S x c) (w : Seam G S c y h t)
    (v' : Exposed G S y) (a : G.Adj x u) (b : G.Adj y v) :
    2 * count P G x u ≤ count P G y v := by
  rw [r.equal d a w.first.1.symm]
  exact w.twice d atlas v' w.first.1.symm b

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
