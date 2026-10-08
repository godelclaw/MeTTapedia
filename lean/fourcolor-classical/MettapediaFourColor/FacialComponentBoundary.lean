import MettapediaFourColor.FacialArcSeparation
import MettapediaFourColor.GraphSphericalEuler
import MettapediaFourColor.GraphTriangulationEuler
import Mettapedia.GraphTheory.FourColor.KempeChainCertificate

/-!
# Joint boundary geometry of actual vertex-colouring components

A collar embeds an exterior graph away from one centre of a spherical
rotation and reads its ports in the centre's cyclic order. Distinct
components of one colour pair are noncrossing. Components of disjoint
colour pairs are jointly noncrossing in the same actual colouring.

The proofs construct paths inside the specified connected components.
They impose neither cubicity nor a bound on the boundary or component size.
-/

namespace FourColor.FacialComponentBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24SimpleGraphFaceDualConnectedness

variable {V : Type} {W α : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}

noncomputable section

/-- Paths retain membership of the same specified component at every
vertex, not just membership of the two-coloured set. -/
theorem component_walk (C : H.Coloring α) (a b : α)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    {u v : W} (hu : u ∈ C.kempeComponentSet a b K)
    (hv : v ∈ C.kempeComponentSet a b K) :
    ∃ p : H.Walk u v, ∀ z ∈ p.support, z ∈ C.kempeComponentSet a b K := by
  classical
  obtain ⟨hua,huK⟩ := hu
  obtain ⟨hva,hvK⟩ := hv
  obtain ⟨p⟩ := ConnectedComponent.exact (huK.trans hvK.symm)
  let forget : C.bicoloredSubgraph a b →g H := ⟨Subtype.val,fun h => h⟩
  refine ⟨p.map forget,?_⟩
  intro z hz
  rw [Walk.support_map] at hz
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
  refine ⟨t.property,?_⟩
  exact (ConnectedComponent.sound (p.takeUntil t ht).reachable.symm).trans huK

/-- An actual exterior graph embedded away from a centre. The consecutive
turns specify its ordered boundary independently of any colouring. -/
structure Collar (H : SimpleGraph W) (data : Data G) (n : ℕ) where
  centre : V
  read : H →g G
  read_injective : Function.Injective read
  outside : ∀ w, read w ≠ centre
  port : Fin n → W
  port_injective : Function.Injective port
  edge : ∀ i, G.Adj centre (read (port i))
  turn : ∀ i j : Fin n, i.val + 1 = j.val →
    data.toRotationSystem.phi ⟨(read (port i),centre),(edge i).symm⟩ =
      ⟨(centre,read (port j)),edge j⟩

namespace Collar

variable {data : Data G} {n : ℕ} (s : Collar H data n)
  (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
  (planar : (SimpleGraphBridge.rotationHypermap data).Planar)

include cyclic connected planar in
/-- Vertex-disjoint exterior paths cannot have alternating port endpoints. -/
theorem paths (u x v y : Fin n) (ux : u < x) (xv : x < v) (vy : v < y)
    (p : H.Walk (s.port u) (s.port v))
    (q : H.Walk (s.port x) (s.port y))
    (apart : ∀ w ∈ q.support, w ∉ p.support) : False := by
  have outside {a b : W} (p : H.Walk a b) : s.centre ∉ (p.map s.read).support := by
    rw [Walk.support_map,List.mem_map]
    rintro ⟨w,_,same⟩
    exact s.outside w same
  have disjoint : ∀ w ∈ (q.map s.read).support, w ∉ (p.map s.read).support := by
    intro w hw hp
    rw [Walk.support_map] at hw hp
    obtain ⟨a,ha,ea⟩ := List.mem_map.mp hw
    obtain ⟨b,hb,eb⟩ := List.mem_map.mp hp
    have same : a = b := s.read_injective (ea.trans eb.symm)
    exact apart a ha (same ▸ hb)
  have : Nontrivial V := ⟨⟨s.centre,s.read (s.port u),(s.edge u).ne⟩⟩
  exact FacialArcSeparation.no_crossing data
    (hasCyclicVertexRotations_implies_vertexRotationCyclic G data cyclic)
    (GoertzelV24NonisolatedFaceDualConnectedness.orbitFaceInteriorDual_connected_of_simpleGraph
      data connected cyclic) connected
    (GraphSphericalEuler.balance data cyclic connected
      (GraphTriangulationEuler.covered connected) planar)
    (fun i => s.read (s.port i)) (s.read_injective.comp s.port_injective)
    s.edge s.turn u x v y ux xv vy
    (p.map s.read) (outside p) (q.map s.read) (outside q) disjoint

include cyclic connected planar in
/-- Separation applies to the supplied actual component sets. -/
theorem component_blocks (C : H.Coloring α) (a b c d : α)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (L : (C.bicoloredSubgraph c d).ConnectedComponent)
    (apart : ∀ w, w ∈ C.kempeComponentSet a b K →
      w ∈ C.kempeComponentSet c d L → False)
    (u x v y : Fin n) (ux : u < x) (xv : x < v) (vy : v < y)
    (mu : s.port u ∈ C.kempeComponentSet a b K)
    (mv : s.port v ∈ C.kempeComponentSet a b K)
    (mx : s.port x ∈ C.kempeComponentSet c d L) :
    s.port y ∉ C.kempeComponentSet c d L := by
  intro my
  obtain ⟨p,hp⟩ := component_walk C a b K mu mv
  obtain ⟨q,hq⟩ := component_walk C c d L mx my
  apply s.paths cyclic connected planar u x v y ux xv vy p q
  intro w hw hp'
  exact apart w (hp w hp') (hq w hw)

include cyclic connected planar in
/-- Different components of one pair have noncrossing boundary blocks. -/
theorem same_pair (C : H.Coloring α) (a b : α)
    (K L : (C.bicoloredSubgraph a b).ConnectedComponent) (different : K ≠ L)
    (u x v y : Fin n) (ux : u < x) (xv : x < v) (vy : v < y)
    (mu : s.port u ∈ C.kempeComponentSet a b K)
    (mv : s.port v ∈ C.kempeComponentSet a b K)
    (mx : s.port x ∈ C.kempeComponentSet a b L) :
    s.port y ∉ C.kempeComponentSet a b L := by
  apply s.component_blocks cyclic connected planar C a b a b K L _
    u x v y ux xv vy mu mv mx
  rintro w ⟨_,hK⟩ ⟨_,hL⟩
  exact different (hK.symm.trans hL)

include cyclic connected planar in
/-- Complementary pairs share the same planar geometry. Their component
blocks cannot be chosen as independent marginal possibilities. -/
theorem complementary (C : H.Coloring α) (a b c d : α)
    (apart : ∀ e, (e = a ∨ e = b) → (e = c ∨ e = d) → False)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent)
    (L : (C.bicoloredSubgraph c d).ConnectedComponent)
    (u x v y : Fin n) (ux : u < x) (xv : x < v) (vy : v < y)
    (mu : s.port u ∈ C.kempeComponentSet a b K)
    (mv : s.port v ∈ C.kempeComponentSet a b K)
    (mx : s.port x ∈ C.kempeComponentSet c d L) :
    s.port y ∉ C.kempeComponentSet c d L := by
  apply s.component_blocks cyclic connected planar C a b c d K L _
    u x v y ux xv vy mu mv mx
  intro w hK hL
  exact apart (C w) (C.mem_bicoloredSet_of_mem_kempeComponentSet hK)
    (C.mem_bicoloredSet_of_mem_kempeComponentSet hL)

include cyclic connected planar in
/-- Reading the two current anchor components produces an actual
alternative: at least one of the alternating connections is absent. -/
theorem connection_alternative (C : H.Coloring α) (a b c d : α)
    (apart : ∀ e, (e = a ∨ e = b) → (e = c ∨ e = d) → False)
    (u x v y : Fin n) (ux : u < x) (xv : x < v) (vy : v < y)
    (activeU : C (s.port u) = a ∨ C (s.port u) = b)
    (activeX : C (s.port x) = c ∨ C (s.port x) = d) :
    let K := (C.bicoloredSubgraph a b).connectedComponentMk ⟨s.port u,activeU⟩
    let L := (C.bicoloredSubgraph c d).connectedComponentMk ⟨s.port x,activeX⟩
    s.port v ∉ C.kempeComponentSet a b K ∨
      s.port y ∉ C.kempeComponentSet c d L := by
  dsimp only
  by_cases mv : s.port v ∈ C.kempeComponentSet a b
      ((C.bicoloredSubgraph a b).connectedComponentMk ⟨s.port u,activeU⟩)
  · exact Or.inr (s.complementary cyclic connected planar C a b c d apart _ _
      u x v y ux xv vy (C.mem_kempeComponentSet_self activeU) mv
        (C.mem_kempeComponentSet_self activeX))
  · exact Or.inl mv

end Collar
end
end FourColor.FacialComponentBoundary
