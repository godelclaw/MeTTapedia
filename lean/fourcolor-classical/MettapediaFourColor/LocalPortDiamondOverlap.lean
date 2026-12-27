import MettapediaFourColor.LocalPortDiamondChain

/-!
# Geometric returns via a third pentagon or a second orientation
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

open Triple (dart)
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {x y h t : W} {b : Fin 8 → W} {p q : W → Ink}
variable [G.LocallyFinite] {S : W → Prop} {P : (W → Ink) → Prop}
  {r : Fin 6 → W} {e a d : G.Dart}

theorem relay {i j : Fin 6} (c : RimAt R h r) (dst : S (r i)) (src : S (r j))
    (f : G.degree (r i) = 5) (g : G.degree (r j) = 5) (a : G.Adj (r i) (r j)) :
    Toward R S (dart (c.spoke i)) (dart (c.spoke j)) := by
  apply Toward.old
  exact .trans (.flip _) (.trans (.five dst f (c.spoke i).symm a)
    (.trans (.flip _) (.trans (.five src g a.symm (c.spoke j).symm) (.flip _))))

namespace Site

variable (l : Site R S h r) (tri : Triangular R)
include l

include tri in
theorem right_five (a : S (r 3)) (d : G.degree (r 3) = 5) :
    Toward R S (l.wire 3) (l.wire 2) :=
  relay l.row a l.right d l.y5 (l.row.edge tri 2).symm

include tri in
theorem left_five (a : S (r 5)) (d : G.degree (r 5) = 5) :
    Toward R S (l.wire 5) (l.wire 0) :=
  relay l.row a l.left d l.x5 (l.row.edge tri 5)

/-- The two sites share the same six. The output of each
is literally an input of the other. -/
theorem right_six (a : S (r 3)) (b : S (r 4))
    (d : G.degree (r 3) = 6) (e : G.degree (r 4) = 5) :
    Toward R S (l.wire 4) (l.wire 0) := by
  have n : Site R S h (fun i => r (i + 2)) :=
    ⟨l.row.add 2,l.hub,l.right,a,b,l.y5,d,e⟩
  exact .through (k := 2) (j := 4) n (by decide) (by decide)

theorem left_six (a : S (r 5)) (b : S (r 4))
    (d : G.degree (r 5) = 6) (e : G.degree (r 4) = 5) :
    Toward R S (l.wire 4) (l.wire 2) := by
  have n : Site R S h (fun i => r (i + 4)) :=
    ⟨l.row.add 4,l.hub,b,a,l.left,e,d,l.x5⟩
  exact .through (k := 0) (j := 4) n (by decide) (by decide)

end Site

/-- S contains the inspected centres. The comparison path can travel
through an arbitrary number of other sites within the same set. -/
def Return (R : Data G) (S : W → Prop) :=
  ∃ (h : W) (r : Fin 6 → W) (l : Site R S h r) (j k : Fin 6),
    Exit j ∧ Input k ∧ Toward R S (l.wire j) (l.wire k)

variable (l : Site R S h r)
include l

theorem Site.local_return (tri : Triangular R)
    (a : S (r 3)) (b : S (r 4)) (c : S (r 5))
    (sup : G.degree (r 3) = 5 ∨ G.degree (r 5) = 5 ∨
      G.degree (r 4) = 5 ∧ (G.degree (r 3) = 6 ∨ G.degree (r 5) = 6)) :
    Return R S := by
  rcases sup with d|d|⟨d,e|e⟩
  · exact ⟨_,_,l,3,2,by decide,by decide,l.right_five tri a d⟩
  · exact ⟨_,_,l,5,0,by decide,by decide,l.left_five tri c d⟩
  · exact ⟨_,_,l,4,0,by decide,by decide,l.right_six a b e d⟩
  · exact ⟨_,_,l,4,2,by decide,by decide,l.left_six c b e d⟩

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
