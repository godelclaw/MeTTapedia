import MettapediaFourColor.LocalPortHeightEuler

/-!
# Ten paths suffice when pentagons are paired

The very same marks may force large changes at every opening. The
positive result supplies a full colouring directly and does not claim
a sequence of exchanges from each given start.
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

include sphere

theorem law (g : Geometry G) (pair : PairingChange G C) (ok : EvenRest D C)
    (b : Lines G C n) (many : 2 * size C ≤ n + 2) :
    ∃ r M, req G r = C ∧ State G M r ∧ Full G M ∧ TaitColorable G := by
  obtain ⟨r,z,h⟩ := signs sphere pair ok
  subst C
  have w := b.wide g h many
  obtain ⟨M,s,m⟩ := (completion g h).mp w
  exact ⟨r,M,rfl,s,m,colour g h w⟩

theorem Paired.ten (g : Geometry G) (pair : PairingChange G C) (h : Paired D C)
    (b : Lines G C 10) : TaitColorable G := by
  obtain ⟨_,_,_,_,_,t⟩ := law sphere g pair h.even b (by rw [h.six sphere pair])
  exact t

theorem Paired.gain (g : Geometry G) (pair : PairingChange G C) (h : Paired D C)
    (b : Lines G C 10) {p : V → F2} {U : Finset V} (u : Narrow G p U) :
    ∃ t, Better G p t :=
  gain_of_tait g u (h.ten sphere g pair b)

def Spaced (G C : SimpleGraph V) (d : ℕ) :=
  ∀ x y, C.Adj x y → ∀ i j, C.Adj i j → s(i, j) ≠ s(x, y) →
    d ≤ min (G.dist x i) (G.dist y i)

theorem required (g : Geometry G) (pair : PairingChange G C) (ok : EvenRest D C)
    (far : Spaced G C d) (mark : C.Adj x y) (start : EqualArms G x y f a)
    (walk : Relation.ReflTransGen (Edit G x y n) f q)
    (e : G.Adj x i) (l : G.Adj x j) (iy : i ≠ y) (jy : j ≠ y)
    (split : q s(x, i) ≠ q s(x, j)) : 2*d+1 ≤ n := by
  obtain ⟨r,z,_⟩ := signs sphere pair ok
  subst C
  have iso : Isolated G r x y d := ⟨mark,far x y mark⟩
  refine iso.required (fun t => ?_) start walk e l iy jy split
  refine Eq.trans ?_ (g.cubic t)
  exact congrArg (@SimpleGraph.degree V G t) (Subsingleton.elim _ _)

end Fence

end
end FourColor.Augment.Local.Port.Height
