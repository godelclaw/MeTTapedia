import MettapediaFourColor.LocalPortChamberEven

/-!
# Low-bit alternatives at actual pentagon contacts

The opposite blockages can be chosen nearest among all viable
assignments. At the intersection we either encounter an even face of
size at least eight or an edge where the two bits exchange places.
In the latter case either single change produces a mixed odd walk.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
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

open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {u' : Fin 6 ↪ V} {r : V → F2} {W : Finset V}

private theorem first_edge {A : Type} {H : SimpleGraph A} {x y : A}
    (path : H.Reachable x y) (ne : x ≠ y) : ∃ t, H.Adj x t := by
  obtain ⟨p⟩ := path
  cases p with
  | nil => exact (ne rfl).elim
  | cons h _ => exact ⟨_,h⟩

abbrev Jam (H : SimpleGraph (Face D)) (a c : Face D → F2) (u : Face D) :=
  ∃ x, ∃ t : (graph H (change a c u)).Walk x x, t.length % 2 = 1 ∧ u ∈ t.support ∧
    ∃ j ∈ t.support, a j = c u ∧ c j = a u

def Block (D : Data G) (v : Fin 8 ↪ V) (z : Fin 6 → Face D) :=
  let H := outsideGraph D v
  ∃ a c x, Tight H z a c ∧ x ∉ Set.range z ∧ a x = 0 ∧ c x = 1 ∧
    (graph H a).Reachable (z 0) x ∧ (graph H c).Reachable (z 1) x ∧
    ((Even (ShortFaces.size D.toRotationSystem x) ∧
      8 ≤ ShortFaces.size D.toRotationSystem x) ∨
     ∃ y, H.Adj x y ∧ a y = 1 ∧ c y = 0 ∧ Jam H a c x ∧ Jam H a c y)

include sphere g in
theorem block (f : Figure G v index8 u' net8) (state : Narrow G r W) (none : NoSix D)
    (ok : Vertex.Proper (outsideGraph D v) p) :
    (∃ r', Better G r r') ∨ Block D v (row b) := by
  by_cases win : ∃ r', Better G r r'
  · exact .inl win
  right
  have ring := ordered sphere g b f
  have disk := PortRing.planar sphere g ring
  have no : Stuck (outsideGraph D v) (row b) := by
    intro q h fill
    obtain ⟨t,_,c⟩ := (rebuild sphere g b f h).mp fill
    exact win (gain_of_tait g state (colour sphere g c))
  obtain ⟨a,c,l⟩ := minimize disk no ok
  obtain ⟨x,off,left0,right1,s,t⟩ := opposed disk.divides l.left l.right
  refine ⟨a,c,x,l,off,left0,right1,s,t,?_⟩
  have ne : a x ≠ c x := by rw [left0,right1]; exact zero_ne_one
  by_cases h : Opposite (outsideGraph D v) a c x
  · obtain ⟨y,e,d,k⟩ := h
    rw [right1] at d
    rw [left0] at k
    have diff : a y ≠ c y := by rw [d,k]; exact one_ne_zero
    exact .inr ⟨y,e,d,k,l.one ne (fun q => diff (q.2 y e.ne.symm)),
      l.one diff (fun q => ne (q.2 x e.ne))⟩
  obtain ⟨y,edge⟩ := first_edge s.symm (fun e => off ⟨0,e.symm⟩)
  obtain ⟨_,j,k,at_x,_⟩ := edge.1
  have even := even_face sphere g ring off at_x k ne h l.left.1 l.right.1
  refine .inl ⟨even,?_⟩
  have ge := Contact.girth D sphere g x
  have nn := none x
  obtain ⟨n,e⟩ := even
  omega

def site (D : Data G) (m : G.Dart) :=
  ∃ (v : Fin 8 ↪ V) (b : Joined G (around D) v), v 0 = m.snd ∧ v 4 = m.fst ∧
    Block D v (row b)

include sphere g in
theorem many (internal : CubicDualInternallySixConnected G)
    (size : 20 ≤ Fintype.card V) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r W) (none : NoSix D) :
    (∃ r', Better G r r') ∨ 47 ≤ (Finset.univ.filter (site D)).card := by
  by_cases win : ∃ r', Better G r r'
  · exact .inl win
  right
  apply (Barrier.geometry g sphere internal).trans
  apply Finset.card_le_card
  intro l hl
  obtain ⟨mem,_,a|c⟩ := Finset.mem_filter.mp hl
  · obtain ⟨_,v,x,y,b,_⟩ := a
    obtain ⟨u,f,_⟩ := b.shape g internal size
    obtain ⟨_,o⟩ := all _ _ b.top.mi
    obtain ⟨_,_,ok⟩ := initial sphere g o
    exact Finset.mem_filter.mpr ⟨mem,v,b,x,y,(block sphere g b f state none ok).resolve_left win⟩
  exact (none _ c.1).elim

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
