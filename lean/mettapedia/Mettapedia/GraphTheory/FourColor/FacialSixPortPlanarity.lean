import Mettapedia.GraphTheory.FourColor.SixPortComponentExchange
import Mettapedia.GraphTheory.FourColor.FacialCoronaTraversal
import Mettapedia.GraphTheory.Embedding.FaceCut

/-! # Outside connections at a spherical facial hexagon

A subgraph avoids the six edges of an actual facial hexagon in a cubic
sphere map. Two disjoint components of that subgraph cannot join alternating
hexagon vertices. Closing one route along a hexagon arc supplies an exact
spherical face cut; transport along the other route contradicts its sides.

Consequently every exact outside matching is noncrossing. This supplies
the geometric hypothesis of `SixPortComponentExchange`, with no strand
length bound and no supplied boundary-return or noose witness. Extracting
the matching from an arbitrary coloured component and supplying a useful
exchange in every native class remain separate obligations.
-/

namespace Mettapedia.GraphTheory.FourColor.FacialSixPortPlanarity

set_option backward.isDefEq.respectTransparency false

open SimpleGraph

private def ring : SimpleGraph (Fin 6) where
  Adj x y := y = x + 1 ∨ x = y + 1
  symm := ⟨by intro x y h; exact h.symm⟩
  loopless := ⟨by decide +kernel⟩

private instance : DecidableRel ring.Adj := by dsimp [ring]; infer_instance

private def interval (a b : Fin 6) : List (Fin 6) :=
  (List.finRange 6).filter fun k => a ≤ k ∧ k ≤ b

private theorem interval_nonempty : ∀ a b, a ≤ b → interval a b ≠ [] := by decide +kernel
private theorem interval_chain : ∀ a b, (interval a b).IsChain ring.Adj := by decide +kernel
private theorem interval_head : ∀ a b (hab : a ≤ b),
    (interval a b).head (interval_nonempty a b hab) = a := by decide +kernel
private theorem interval_last : ∀ a b (hab : a ≤ b),
    (interval a b).getLast (interval_nonempty a b hab) = b := by decide +kernel

private def ringArc (a b : Fin 6) (hab : a ≤ b) : ring.Walk a b :=
  (Walk.ofSupport (interval a b) (interval_nonempty a b hab) (interval_chain a b)).copy
    (interval_head a b hab) (interval_last a b hab)

private theorem ringArc_trail : ∀ a b (hab : a ≤ b), (ringArc a b hab).IsTrail := by
  simp only [Walk.isTrail_def]
  decide +kernel

private theorem ringArc_edge : ∀ a b (hab : a ≤ b) (k : Fin 6),
    s(k,k+1) ∈ (ringArc a b hab).edges ↔ a ≤ k ∧ k < b := by decide +kernel

private theorem ringArc_edges : ∀ a b (hab : a ≤ b) e,
    e ∈ (ringArc a b hab).edges → ∃ k : Fin 6, e = s(k,k+1) := by decide +kernel

private theorem crossing_sorted : ∀ p r q s : Fin 6,
    GoertzelV24HexagonPairingTargetAwareBoundary.ChordsCross p r q s ↔
      (min p r < min q s ∧ min q s < max p r ∧ max p r < max q s) ∨
      (min q s < min p r ∧ min p r < max q s ∧ max q s < max p r) := by
  unfold GoertzelV24HexagonPairingTargetAwareBoundary.ChordsCross
  decide +kernel

private theorem mate_minmax (mate : Fin 6 → Fin 6) (inv : Function.Involutive mate)
    (p : Fin 6) : mate (min p (mate p)) = max p (mate p) := by
  by_cases hp : p ≤ mate p
  · simp only [min_eq_left hp,max_eq_right hp]
  · have hq : mate p ≤ p := le_of_not_ge hp
    simpa only [min_eq_right hq,max_eq_left hq] using inv p

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceTwoSided GoertzelV24OrbitFaceCurvatureBulk
open SimpleGraphDartRotation PhysicalForkCodeFaces

noncomputable section

variable (data : Data G) (center : Fin 6 → data.toRotationSystem.D)
  (step : ∀ i, data.toRotationSystem.phi (center i) = center (i+1))

def port (i : Fin 6) : V := (center i).fst

include step

theorem center_snd (i : Fin 6) : (center i).snd = port data center (i+1) := by
  have h := congrArg data.toRotationSystem.vertOf (step i)
  rw [RotationSystem.vert_phi_eq_vert_alpha] at h
  exact h

def ringMap : ring →g G where
  toFun := port data center
  map_rel' := by
    intro i j h
    rcases h with h | h
    · subst j
      rw [← center_snd data center step i]
      exact (center i).adj
    · subst i
      rw [← center_snd data center step j]
      exact (center j).adj.symm

theorem center_edge (i : Fin 6) :
    (center i).edge = s(port data center i,port data center (i+1)) := by
  change s((center i).fst,(center i).snd) = _
  rw [center_snd data center step i]
  rfl

def arc (a b : Fin 6) (hab : a ≤ b) : G.Walk (port data center a) (port data center b) :=
  (ringArc a b hab).map (ringMap data center step)

theorem arc_trail (injective : Function.Injective (port data center))
    (a b : Fin 6) (hab : a ≤ b) : (arc data center step a b hab).IsTrail :=
  (ringArc_trail a b hab).map injective

theorem arc_edges (a b : Fin 6) (hab : a ≤ b) {e : Sym2 V}
    (he : e ∈ (arc data center step a b hab).edges) :
    ∃ k : Fin 6, e = (center k).edge := by
  rw [arc,Walk.edges_map] at he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  obtain ⟨k,rfl⟩ := ringArc_edges a b hab f hf
  exact ⟨k,(center_edge data center step k).symm⟩

theorem arc_edge (injective : Function.Injective (port data center))
    (a b : Fin 6) (hab : a ≤ b) (k : Fin 6) :
    (center k).edge ∈ (arc data center step a b hab).edges ↔ a ≤ k ∧ k < b := by
  rw [center_edge data center step k,arc,Walk.edges_map]
  have hi : Function.Injective (Sym2.map (ringMap data center step)) :=
    Sym2.map.injective injective
  change Sym2.map (ringMap data center step) s(k,k+1) ∈
    (ringArc a b hab).edges.map (Sym2.map (ringMap data center step)) ↔ _
  rw [List.mem_map_of_injective hi]
  exact ringArc_edge a b hab k

theorem center_faces (i j : Fin 6) :
    dartOrbitFace data.toRotationSystem (center i) =
      dartOrbitFace data.toRotationSystem (center j) := by
  have next (k : Fin 6) : dartOrbitFace data.toRotationSystem (center (k+1)) =
      dartOrbitFace data.toRotationSystem (center k) := by
    rw [← step k]
    exact dartOrbitFace_phi_eq _ _
  have n0 := next 0; have n1 := next 1; have n2 := next 2
  have n3 := next 3; have n4 := next 4
  have all (k : Fin 6) : dartOrbitFace data.toRotationSystem (center k) =
      dartOrbitFace data.toRotationSystem (center 0) := by
    fin_cases k <;> grind
  exact (all i).trans (all j).symm

/-- A dart leaving a facial corner along neither boundary edge is the
literal third dart in its cubic rotation. -/
theorem off_face_dart (cubic : Cubic3 data.toRotationSystem) (i : Fin 6)
    (dart : data.toRotationSystem.D) (atVertex : dart.fst = port data center i)
    (off : ∀ k, dart.edge ≠ (center k).edge) :
    dart = data.toRotationSystem.rho (center i) := by
  have prevStep := step (i-1)
  simp only [sub_add_cancel] at prevStep
  have prev : data.toRotationSystem.rho (data.toRotationSystem.rho (center i)) =
      data.toRotationSystem.alpha (center (i-1)) := by
    rw [← prevStep,RotationSystem.phi_apply]
    exact cubic.cube _
  rcases cubic.fiber (center i) dart atVertex with h | h | h
  · exact ((off i) (congrArg Dart.edge h)).elim
  · exact h
  · apply False.elim
    apply off (i-1)
    rw [h,prev]
    change (center (i-1)).symm.edge = (center (i-1)).edge
    simp

variable (outside : SimpleGraph V) (incl : outside ≤ G)
  (avoids : ∀ k, ¬outside.Adj (port data center k) (port data center (k+1)))

include avoids

theorem mapped_walk_avoids {x y : V} (walk : outside.Walk x y)
    {e : Sym2 V} (he : e ∈ (walk.mapLe incl).edges) (k : Fin 6) :
    e ≠ (center k).edge := by
  intro same
  have mem : (center k).edge ∈ walk.edges := by
    simpa only [Walk.edges_mapLe_eq_edges,same] using he
  rw [center_edge data center step k] at mem
  exact avoids k (walk.adj_of_mem_edges mem)

omit step avoids [Fintype V] in
theorem walk_edges_disjoint_of_unreachable {a b c d : V}
    (p : outside.Walk a c) (q : outside.Walk b d) (unreachable : ¬outside.Reachable a b) :
    p.edges.Disjoint q.edges := by
  apply List.disjoint_left.mpr
  intro e hp hq
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxP := p.fst_mem_support_of_mem_edges hp
    have hxQ := q.fst_mem_support_of_mem_edges hq
    exact unreachable ((p.takeUntil x hxP).reachable.trans (q.takeUntil x hxQ).reachable.symm)

include incl in
/-- The separator is constructed from an actual outside path and a facial
arc. Neither a closed walk nor a diagrammatic separation is postulated. -/
theorem alternating_connections_impossible
    (twoSided : OrbitFacesTwoSided data.toRotationSystem)
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
    (connected : G.Connected) (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (cubic : data.toRotationSystem.IsCubic)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (injective : Function.Injective (port data center))
    (a b c d : Fin 6) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ac : outside.Reachable (port data center a) (port data center c))
    (bd : outside.Reachable (port data center b) (port data center d))
    (ab : ¬outside.Reachable (port data center a) (port data center b)) : False := by
  classical
  have hac := (hab.trans hbc).le
  obtain ⟨P,hP⟩ := ac.exists_isPath
  obtain ⟨Q,hQ⟩ := bd.exists_isPath
  let p := P.mapLe incl
  let q := Q.mapLe incl
  let wall := arc data center step a c hac
  let separator := wall.append p.reverse
  have hp : p.IsTrail := hP.isTrail.mapLe incl
  have hq : q.IsTrail := hQ.isTrail.mapLe incl
  have hwall : wall.IsTrail := arc_trail data center step injective a c hac
  have disjoint : wall.edges.Disjoint p.reverse.edges := by
    apply List.disjoint_left.mpr
    intro e heWall heP
    have heP' : e ∈ p.edges := by simpa only [Walk.edges_reverse,List.mem_reverse] using heP
    obtain ⟨k,hk⟩ := arc_edges data center step a c hac heWall
    exact mapped_walk_avoids data center step outside incl avoids P heP' k hk
  have trail : separator.IsTrail := (Walk.isTrail_append _ _).mpr ⟨hwall,hp.reverse,disjoint⟩
  have pq : p.edges.Disjoint q.edges := by
    simpa only [p,q,Walk.edges_mapLe_eq_edges] using
      walk_edges_disjoint_of_unreachable outside P Q ab
  have qoff : ∀ edge : G.edgeSet, edge.1 ∈ q.edges → edge.1 ∉ separator.edges := by
    intro edge heQ heSep
    simp only [separator,Walk.edges_append] at heSep
    rcases List.mem_append.mp heSep with heWall | heP
    · obtain ⟨k,hk⟩ := arc_edges data center step a c hac heWall
      exact mapped_walk_avoids data center step outside incl avoids Q heQ k hk
    · have heP' : edge.1 ∈ p.edges := by simpa only [Walk.edges_reverse,List.mem_reverse] using heP
      exact List.disjoint_left.mp pq heP' heQ
  obtain ⟨cut,_⟩ := Mettapedia.GraphTheory.Embedding.exists_exactFaceCut_of_closedTrail
    data twoSided dual connected sphere separator trail
  have bcut : (center b).edge ∈ separator.edges := by
    simp only [separator,Walk.edges_append]
    apply List.mem_append_left
    exact (arc_edge data center step injective a c hac b).mpr ⟨hab.le,hbc⟩
  have dnot : (center d).edge ∉ separator.edges := by
    intro he
    simp only [separator,Walk.edges_append] at he
    rcases List.mem_append.mp he with heWall | heP
    · have bounds := (arc_edge data center step injective a c hac d).mp heWall
      exact (not_lt_of_ge hcd.le) bounds.2
    · have heP' : (center d).edge ∈ p.edges := by
        simpa only [Walk.edges_reverse,List.mem_reverse] using heP
      exact mapped_walk_avoids data center step outside incl avoids P heP' d rfl
  have nonnil : ¬q.Nil := Walk.not_nil_of_ne (injective.ne (hbc.trans hcd).ne)
  have firstMem : (q.firstDart nonnil).edge ∈ q.edges := by
    rw [q.edge_firstDart nonnil]
    exact q.mk_start_snd_mem_edges nonnil
  have lastMem : (q.lastDart nonnil).edge ∈ q.edges := by
    rw [q.edge_lastDart nonnil]
    exact q.mk_penultimate_end_mem_edges nonnil
  have first := off_face_dart data center step (cubic3_of data.toRotationSystem cubic rotation)
    b (q.firstDart nonnil) rfl (fun k =>
      mapped_walk_avoids data center step outside incl avoids Q firstMem k)
  have last := off_face_dart data center step (cubic3_of data.toRotationSystem cubic rotation)
    d (data.toRotationSystem.alpha (q.lastDart nonnil)) rfl (by
      intro k same
      apply mapped_walk_avoids data center step outside incl avoids Q lastMem k
      change (q.lastDart nonnil).symm.edge = (center k).edge at same
      simpa using same)
  have transport := data.trail_labels_eq_firstDart_alpha_lastDart_of_walk_edges_not_cut
    cubic rotation cut.label (fun edge : G.edgeSet => edge.1 ∈ separator.edges)
      cut.separates q nonnil hq qoff
  rw [first,last] at transport
  have outer : cut.label (dartOrbitFace data.toRotationSystem
      (data.toRotationSystem.alpha (center b))) =
      cut.label (dartOrbitFace data.toRotationSystem
      (data.toRotationSystem.alpha (center d))) := by
    rw [dartOrbitFace_alpha_eq_dartOrbitFace_rho,
      dartOrbitFace_alpha_eq_dartOrbitFace_rho]
    exact transport
  have jump := (cut.separates (center b)).mpr bcut
  have flat := cut.label_eq_opposite_of_not_selected (center d) dnot
  apply jump
  exact (congrArg cut.label (center_faces data center step b d)).trans (flat.trans outer.symm)

include incl in
/-- Spherical facial geometry supplies joint noncrossing for the exact
outside relation. Connectivity is tested in the whole supplied subgraph. -/
theorem outside_matching_noncrossing
    (twoSided : OrbitFacesTwoSided data.toRotationSystem)
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
    (connected : G.Connected) (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (cubic : data.toRotationSystem.IsCubic)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (injective : Function.Injective (port data center))
    (mate : Fin 6 → Fin 6) (inv : Function.Involutive mate)
    (links : SixPortComponentExchange.OutsideMatching outside (port data center) mate) :
    GoertzelV24HexagonPairingTargetAwareBoundary.IsNoncrossingMatching mate := by
  have ordered (a b c d : Fin 6) (hab : a < b) (hbc : b < c) (hcd : c < d)
      (ma : mate a = c) (mb : mate b = d) : False := by
    apply alternating_connections_impossible data center step outside incl avoids
      twoSided dual connected sphere cubic rotation injective a b c d hab hbc hcd
    · exact (links a c).mpr (Or.inr ma.symm)
    · exact (links b d).mpr (Or.inr mb.symm)
    · intro h
      rcases (links a b).mp h with h | h
      · exact hab.ne h.symm
      · exact hbc.ne (h.trans ma)
  intro p q crossing
  rcases (crossing_sorted p (mate p) q (mate q)).mp crossing with h | h
  · exact ordered _ _ _ _ h.1 h.2.1 h.2.2 (mate_minmax mate inv p) (mate_minmax mate inv q)
  · exact ordered _ _ _ _ h.1 h.2.1 h.2.2 (mate_minmax mate inv q) (mate_minmax mate inv p)

include incl in
/-- Geometric noncrossing discharges the planar premise of the uniform
exchange. Exact matching and old connectedness remain explicit inputs. -/
theorem embedded_component_strictly_shrinks
    (twoSided : OrbitFacesTwoSided data.toRotationSystem)
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
    (connected : G.Connected) (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (cubic : data.toRotationSystem.IsCubic)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (injective : Function.Injective (port data center))
    (mate : Fin 6 → Fin 6) (inv : Function.Involutive mate) (moved : ∀ p, mate p ≠ p)
    (links : SixPortComponentExchange.OutsideMatching outside (port data center) mate)
    (oldConnected : ∀ p q,
      (SixPortComponentExchange.splice outside (port data center)
        HexagonExcursionExchange.before).Reachable (port data center p) (port data center q))
    (p : Fin 6) :
    {x | (SixPortComponentExchange.splice outside (port data center)
      HexagonExcursionExchange.after).Reachable (port data center p) x} ⊂
    {x | (SixPortComponentExchange.splice outside (port data center)
      HexagonExcursionExchange.before).Reachable (port data center p) x} := by
  have planar := outside_matching_noncrossing data center step outside incl avoids
    twoSided dual connected sphere cubic rotation injective mate inv links
  exact SixPortComponentExchange.component_strictly_shrinks outside (port data center)
    mate links ⟨inv,moved,planar⟩ oldConnected p

end
end Mettapedia.GraphTheory.FourColor.FacialSixPortPlanarity
