import MettapediaFourColor.LocalPortSeamSphere

/-!
# Connected disagreements at the supplied contacts

Every nearest pair has the directed reachability constraint for
every pair of lifts. Its changing vertices lie together even
after all terminal regions common to the two states are removed.
If the forward change is unique and its face has at most nine
sides, at most one reverse change can be distant.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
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
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Bend
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {u' : Fin 6 ↪ V} {x y k : Face D} {a : Bool} {c c' : Face D → F2}

variable {r : V → F2} {W : Finset V}


def Linked (D : Data G) (v : Fin 8 ↪ V) (z : Fin 6 → Face D) :=
  let H := outsideGraph D v
  ∃ a c x, Tight H z a c ∧ x ∉ Set.range z ∧ a x = 0 ∧ c x = 1 ∧
    (graph H a).Reachable (z 0) x ∧ (graph H c).Reachable (z 1) x ∧
    Drive H a c ∧
    (∀ y, a y ≠ c y → (Inward H z a c).Reachable x y) ∧
    ((∃ i, i ≠ x ∧ a i = 0 ∧ c i = 1) ∨
      10 ≤ ShortFaces.size D.toRotationSystem x ∨
      (Localized H a c x (ShortFaces.size D.toRotationSystem x) ∧
        (8 ≤ ShortFaces.size D.toRotationSystem x ∨
        (ShortFaces.size D.toRotationSystem x = 7 ∧
          ∃ y, H.Adj x y ∧ a y = 1 ∧ c y = 0 ∧
            (∀ i, i ≠ x → i ≠ y → a i = c i) ∧ Walls D x y a ∧
            ∀ u : Bool, ∀ j : Fin 3, j ≠ 0 → Touch H x y (Bend.ends z u 0) →
              ¬ Touch H x y (Bend.ends z u j)))))

include sphere g in
theorem linked (five : CyclicallyFiveEdgeConnected G)
    (f : Figure G v index8 u' net8) (rem : Remaining D v (row b)) :
    Linked D v (row b) := by
  obtain ⟨a,c,x,l,off,bx,cx,s,t,cases'⟩ := rem
  have ring := ordered sphere g b f
  have dx : a x ≠ c x := by rw [bx,cx]; exact zero_ne_one
  refine ⟨a,c,x,l,off,bx,cx,s,t,drive l,fun _ => inward l
    (PortRing.planar sphere g ring).divides dx,?_⟩
  by_cases extra : ∃ i, i ≠ x ∧ a i = 0 ∧ c i = 1
  · exact .inl extra
  by_cases big : 10 ≤ ShortFaces.size D.toRotationSystem x
  · exact .inr (.inl big)
  exact .inr (.inr ⟨on_sphere sphere g b five f l off bx cx s extra (by omega),
    cases'.resolve_left extra⟩)

def contact (D : Data G) (m : G.Dart) :=
  ∃ (v : Fin 8 ↪ V) (b : Joined G (around D) v), v 0 = m.snd ∧ v 4 = m.fst ∧
    Linked D v (row b)

include sphere g in
theorem many (internal : CubicDualInternallySixConnected G)
    (size : 20 ≤ Fintype.card V) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r W) (none : NoSix D) :
    (∃ r', Better G r r') ∨ 47 ≤ (Finset.univ.filter (contact D)).card := by
  apply (supply_survivors sphere g internal size all state none).imp_right
  intro card
  apply card.trans
  apply Finset.card_le_card
  intro m hm
  obtain ⟨mem,v,b,x,y,rem⟩ := Finset.mem_filter.mp hm
  obtain ⟨_,f,_⟩ := b.shape g internal size
  exact Finset.mem_filter.mpr ⟨mem,v,b,x,y,linked sphere g b internal.1 f rem⟩


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Seam
