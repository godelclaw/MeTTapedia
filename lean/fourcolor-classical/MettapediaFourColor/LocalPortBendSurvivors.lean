import MettapediaFourColor.LocalPortBendWalls

/-!
# Surviving contacts after removing the location hypothesis

The one-forward-change branch requires a crossing of size at
least eight, or two large flanks at a heptagon. This is a
condition at each of the supplied contacts. The contacts need
not use distinct crossings.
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

open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {u' : Fin 6 ↪ V} {x y k : Face D} {a : Bool} {c c' : Face D → F2}

variable {r : V → F2} {W : Finset V}

def Remaining (D : Data G) (v : Fin 8 ↪ V) (z : Fin 6 → Face D) :=
  let H := outsideGraph D v
  ∃ a c x, Tight H z a c ∧ x ∉ Set.range z ∧ a x = 0 ∧ c x = 1 ∧
    (graph H a).Reachable (z 0) x ∧ (graph H c).Reachable (z 1) x ∧
    ((∃ i, i ≠ x ∧ a i = 0 ∧ c i = 1) ∨
      8 ≤ ShortFaces.size D.toRotationSystem x ∨
      (ShortFaces.size D.toRotationSystem x = 7 ∧
        ∃ y, H.Adj x y ∧ a y = 1 ∧ c y = 0 ∧
          (∀ i, i ≠ x → i ≠ y → a i = c i) ∧ Walls D x y a ∧
          ∀ u : Bool, ∀ j : Fin 3, j ≠ 0 → Touch H x y (ends z u 0) →
            ¬ Touch H x y (ends z u j)))

include sphere g in
theorem remaining (five : CyclicallyFiveEdgeConnected G)
    (f : Figure G v index8 u' net8) (state : Narrow G r W) (none : NoSix D)
    (ok : Vertex.Proper (outsideGraph D v) p) :
    (∃ r', Better G r r') ∨ Remaining D v (row b) := by
  by_cases win : ∃ r', Better G r r'
  · exact .inl win
  obtain ⟨a,c,x,l,off,bx,cx,s,t,cases'⟩ :=
    (hard sphere g b five f state none ok).resolve_left win
  refine .inr ⟨a,c,x,l,off,bx,cx,s,t,?_⟩
  rcases cases' with extra | big | ⟨seven,y,adj,by',cy,same,_⟩
  · exact .inl extra
  · exact .inr (.inl big)
  have turn : Swap (outsideGraph D v) (row b) false a c x y := by
    refine ⟨⟨l.left,l.right,bx,cx,?_⟩,by',cy,fun i e => same i e.ne.symm⟩
    intro i ne lo
    have iy : i ≠ y := fun e => zero_ne_one
      (lo.symm.trans ((congrArg a e).trans by'))
    exact (same i ne iy).symm.trans lo
  refine .inr (.inr ⟨seven,y,adj,by',cy,same,flanks sphere g b five f none turn adj seven ?_,?_⟩)
  · intro k flank small
    exact win (progress sphere g b five f state turn adj seven small flank)
  have ring := ordered sphere g b f
  have disk := (PortRing.planar sphere g ring).divides
  obtain ⟨_,m,keep,src,dst⟩ := adj
  obtain ⟨t,R,zero⟩ := index src (show (Dual.rim D x).card = 7 from seven)
  have wheel := extract sphere g ring five (offX turn) src keep R
  have base : (outer D ∘ t) 0 = y := (congrArg (outer D) zero).trans dst
  intro u j ne root leaf
  cases u
  · exact cannot_touch turn disk wheel base ne root leaf
  exact cannot_touch turn.rev disk wheel base ne root leaf

def survivor (D : Data G) (m : G.Dart) :=
  ∃ (v : Fin 8 ↪ V) (b : Joined G (around D) v), v 0 = m.snd ∧ v 4 = m.fst ∧
    Remaining D v (row b)

include sphere g in
theorem supply_survivors (internal : CubicDualInternallySixConnected G)
    (size : 20 ≤ Fintype.card V) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r W) (none : NoSix D) :
    (∃ r', Better G r r') ∨ 47 ≤ (Finset.univ.filter (survivor D)).card := by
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
    exact Finset.mem_filter.mpr ⟨mem,v,b,x,y,
      (remaining sphere g b internal.1 f state none ok).resolve_left win⟩
  exact (none _ c.1).elim

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer.Bend
