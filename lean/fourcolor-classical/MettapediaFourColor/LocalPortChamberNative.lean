import MettapediaFourColor.LocalPortChamberFill
import MettapediaFourColor.LocalPortMomentGain
import MettapediaFourColor.LocalPortChamberConflict

/-!
# Geometrically supplied exits in the absence of hexagons

In the no-gain branch, every one-zero start on every shared
pentagon edge gives seven reachable pairs. The alternatives are
in the same class on the same punctured graph. Two returns with identical
boundary colours must disagree at a shared exterior vertex.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber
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
  {x y t : V} {u' : Fin 6 ↪ V}

variable {r : V → F2} {W : Finset V}

include sphere g in
theorem colour (c : whole D q) : TaitColorable G := by
  apply (exists_taitEdgeColoring_iff_exists_nowhereZeroFlow_of_degree_eq_three
    (fun i => (degree_instance_independent i _ _).trans (g.cubic i))).mpr
  refine ⟨_,graph_boundary g (conservation D sphere g q),?_⟩
  rintro ⟨⟨i,j⟩,e⟩
  let l : G.Dart := ⟨(i,j),e⟩
  exact fun eq => c l ((ink_zero _ _).mp ((diff_at D q l).symm.trans eq))

def reachable (b : Joined G (around D) v) (p : Face D → Ink) :=
  Offers (Vertex.Route (outsideGraph D v) p) (row b) ∧
  ∃ q t, exchange (outsideGraph D v) (row b) p q t

include sphere g in
theorem alternative (f : Figure G v index8 u' net8) (state : Narrow G r W)
    (ok : Vertex.Proper (outsideGraph D v) p) :
    (∃ r', Better G r r') ∨ reachable b p := by
  rcases exterior_choices sphere g b f ok with ⟨q,path,a⟩|h
  · obtain ⟨t,_,c⟩ := (rebuild sphere g b f (Vertex.route_proper ok path)).mp a
    exact .inl (gain_of_tait g state (colour sphere g c))
  have disk := PortRing.planar sphere g (ordered sphere g b f)
  by_cases win : ∃ r', Better G r r'
  · exact .inl win
  refine .inr ⟨h,conflict disk ok ?_⟩
  intro q path fill
  obtain ⟨t,_,c⟩ := (rebuild sphere g b f (Vertex.route_proper ok path)).mp fill
  exact win (gain_of_tait g state (colour sphere g c))

def supplied (b : Joined G (around D) v) :=
  (∃ h, Single G (v 4) (v 0) h) ∧
  ∀ h, Single G (v 4) (v 0) h →
    ∃ p, Reads D (v 4) (v 0) p h ∧ Vertex.Proper (outsideGraph D v) p ∧ reachable b p

def opportunity (D : Data G) (l : G.Dart) :=
  ∃ (v : Fin 8 ↪ V) (b : Joined G (around D) v), v 0 = l.snd ∧ v 4 = l.fst ∧ supplied b

include sphere g in
theorem many (internal : CubicDualInternallySixConnected G)
    (size : 20 ≤ Fintype.card V) (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    (state : Narrow G r W) (none : NoSix D) :
    (∃ r', Better G r r') ∨ 47 ≤ (Finset.univ.filter (opportunity D)).card := by
  by_cases win : ∃ r', Better G r r'
  · exact .inl win
  right
  apply (Barrier.geometry g sphere internal).trans
  apply Finset.card_le_card
  intro l hl
  obtain ⟨mem,_,a|c⟩ := Finset.mem_filter.mp hl
  · obtain ⟨_,v,x,y,b,_⟩ := a
    obtain ⟨u,f,_⟩ := b.shape g internal size
    refine Finset.mem_filter.mpr ⟨mem,v,b,x,y,all _ _ b.top.mi,fun h s => ?_⟩
    obtain ⟨p,z,ok⟩ := initial sphere g s
    exact ⟨p,z,ok,(alternative sphere g b f state ok).resolve_left win⟩
  exact (none _ c.1).elim

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber
