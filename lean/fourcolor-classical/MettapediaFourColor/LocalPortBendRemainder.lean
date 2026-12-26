import MettapediaFourColor.LocalPortBendSupply
import MettapediaFourColor.LocalPortBendLocalize

/-!
# Shape of a remaining obstruction at a six-port opening

If exactly one face moves forwards and its size is below eight,
the absence of hexagons makes it a heptagon. The closest pair then
differs at precisely two adjacent faces, with no free pentagon
at either endpoint of their edge.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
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

variable {S : V → Prop} (ring : PortRing D S d) {b c : Face D → F2}

variable {x y k : Face D} {a : Bool}

open Phase.Region.Splice Phase.Region.Splice.Barrier

def Remainder (D : Data G) (H : SimpleGraph (Face D)) (z : Fin 6 → Face D)
    (b c : Face D → F2) (x : Face D) :=
  (∃ i, i ≠ x ∧ b i = 0 ∧ c i = 1) ∨
    8 ≤ ShortFaces.size D.toRotationSystem x ∨
    (ShortFaces.size D.toRotationSystem x = 7 ∧
      ∃ y, H.Adj x y ∧ b y = 1 ∧ c y = 0 ∧
        (∀ i, i ≠ x → i ≠ y → b i = c i) ∧
        ∀ k, Flank D x y k → ShortFaces.size D.toRotationSystem k = 5 → k ∈ Set.range z)

theorem unique (l : Tight (Outside D S) (left D ∘ d) b c) (bx : b x = 0) (cx : c x = 1)
    (only : ¬∃ i, i ≠ x ∧ b i = 0 ∧ c i = 1) :
    Pivot (Outside D S) (left D ∘ d) false b c x := by
  refine ⟨l.left,l.right,bx,cx,fun i ne t => ?_⟩
  exact (bits false _).resolve_right (fun k => only ⟨i,ne,t,k⟩)

include sphere g ring in
theorem restrict (five : CyclicallyFiveEdgeConnected G)
    (none : NoSix D) (stuck : Stuck (Outside D S) (left D ∘ d))
    (l : Tight (Outside D S) (left D ∘ d) b c) (bx : b x = 0) (cx : c x = 1)
    (adj : (Outside D S).Adj x y) (by' : b y = 1) (cy : c y = 0) :
    Remainder D (Outside D S) (left D ∘ d) b c x := by
  unfold Remainder
  by_cases extra : ∃ i, i ≠ x ∧ b i = 0 ∧ c i = 1
  · exact .inl extra
  right
  by_cases big : 8 ≤ ShortFaces.size D.toRotationSystem x
  · exact .inl big
  have piv := unique l bx cx extra
  have disk := (PortRing.planar sphere g ring).divides
  have edge := adj
  obtain ⟨_,m,kept,atX,_⟩ := adj
  have off : x ∉ Set.range (left D ∘ d) := by
    rintro ⟨i,rfl⟩
    exact zero_ne_one (bx.symm.trans ((same_rim l.left.2.1 l.right.2.1 i).trans cx))
  let n' := ShortFaces.size D.toRotationSystem x
  have ge : 5 ≤ n' := Contact.girth D sphere g x
  let : NeZero n' := ⟨by omega⟩
  obtain ⟨v,cycle,_⟩ := index atX (show (Dual.rim D x).card = n' from rfl)
  have w := extract sphere g ring five off atX kept cycle
  have size : n' = 7 := by
    have := piv.bound disk w
    have ne : n' ≠ 6 := none x
    change ¬ 8 ≤ n' at big
    omega
  have diff : b y ≠ c y := by rw [by',cy]; exact one_ne_zero
  have turn := piv.exchange disk w size.le edge diff
  refine .inr ⟨size,y,edge,by',cy,no_tail turn disk w size.le edge l,?_⟩
  intro k flank small
  by_contra free
  have ok {r} (win : Wins (Outside D S) (left D ∘ d) r) : False := by
    obtain ⟨q,hq,fill⟩ := win
    exact stuck q hq.1 fill
  exact (opening sphere g ring five edge size free small flank turn).elim ok ok


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
