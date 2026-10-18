import Mettapedia.GraphTheory.FourColor.L0ExteriorConnectivity
import Mettapedia.GraphTheory.FourColor.L0SewnShoreIso
import Mettapedia.GraphTheory.FourColor.GoertzelV24BridgelessFaceTwoSided
import Mettapedia.GraphTheory.FourColor.ComplementaryShoreKempeNoncrossing

/-! # Geometry of the smaller path from the original pentagon pair

The only repeated path port owners correspond to adjacent owners in the
original pentagon pair. Original triangle exclusion therefore rules out
parallel seam edges after replacement.
-/
namespace Mettapedia.GraphTheory.FourColor.L0OriginalMinimumSupply

open _root_.SimpleGraph
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24RotationMultigraphAdapter
open GoertzelV24FaceDualConnectedness GoertzelV24TwoEdgeCutMinimality
open FullereneL0Geometry FullereneL0ColourContract
open PartialCubicDartSeparation.Realization
open L0SewnCircuitCount (source outside)
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24PortTangleCutParity GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PhysicalKempeNoncrossingClosure GoertzelV24RotationCutDartDecomposition
open GoertzelV24CyclicBondBoundary OpenTanglePortReplacement SerialTangleFaceCode

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))

local instance expandedAdj : DecidableRel (L0ExteriorConnectivity.graph O).Adj := Classical.decRel _

private theorem repeated_port_adjacent : ∀ p q : Fin 6,
    p ≠ q → tree.boundaryVert p = tree.boundaryVert q →
      L0ExteriorConnectivity.coreAdj (pentagons.boundaryVert p) (pentagons.boundaryVert q) := by
  decide +kernel

theorem seam_endpoint_injective
    (triangles : TriangleFree (G := L0ExteriorConnectivity.graph O))
    {p q : Fin 6} (sameOutside : O.boundaryVert p = O.boundaryVert q)
    (sameInside : tree.boundaryVert p = tree.boundaryVert q) : p = q := by
  by_contra different
  have first := (L0ExteriorConnectivity.seam_adj_iff O (O.boundaryVert p) _).mpr
    ⟨p,rfl,rfl⟩
  have second := (L0ExteriorConnectivity.seam_adj_iff O (O.boundaryVert p) _).mpr
    ⟨q,sameOutside.symm,rfl⟩
  exact triangles _ _ _ first
    (L0ExteriorConnectivity.core_adj O (repeated_port_adjacent p q different sameInside)) second.symm

private theorem tree_darts_injective : ∀ i j : OldI,
    tree.interiorVert i = tree.interiorVert j →
      tree.interiorVert (tree.interiorAlpha i) = tree.interiorVert (tree.interiorAlpha j) → i = j := by
  decide +kernel

theorem smaller_primalDart_injective
    (simple : Function.Injective (L0ExteriorConnectivity.expanded O).endpoints)
    (triangles : TriangleFree (G := L0ExteriorConnectivity.graph O)) :
    Function.Injective (primalDart (source O)) := by
  intro d e equal
  have first := congrArg (fun x : (rotationPrimalGraph (source O)).Dart => x.fst) equal
  have second := congrArg (fun x : (rotationPrimalGraph (source O)).Dart => x.snd) equal
  obtain ⟨x,rfl⟩ := composeDartEquiv.surjective d
  obtain ⟨y,rfl⟩ := composeDartEquiv.surjective e
  rcases x with (i | p) | (j | p) <;> rcases y with (k | q) | (l | q)
  all_goals try { cases first }
  all_goals try { cases second }
  · have raw : composeDartEquiv (.inl (.inl i)) =
        (composeDartEquiv (.inl (.inl k)) : (L0ExteriorConnectivity.expanded O).D) := by
      apply primalDart_injective (L0ExteriorConnectivity.expanded O) simple
      apply SimpleGraph.Dart.ext
      exact Prod.ext (congrArg Sum.inl (Sum.inl.inj first))
        (congrArg Sum.inl (Sum.inl.inj second))
    have internal := Sum.inl.inj (Sum.inl.inj (composeDartEquiv.injective raw))
    exact congrArg composeDartEquiv (congrArg (fun i => Sum.inl (Sum.inl i)) internal)
  · have ports := seam_endpoint_injective O triangles (Sum.inl.inj first) (Sum.inr.inj second)
    exact congrArg composeDartEquiv (congrArg (fun p => Sum.inl (Sum.inr p)) ports)
  · have internal := tree_darts_injective j l (Sum.inr.inj first) (Sum.inr.inj second)
    exact congrArg composeDartEquiv (congrArg (fun i => Sum.inr (Sum.inl i)) internal)
  · have ports := seam_endpoint_injective O triangles (Sum.inl.inj second) (Sum.inr.inj first)
    exact congrArg composeDartEquiv (congrArg (fun p => Sum.inr (Sum.inr p)) ports)

private theorem endpoints_injective_of_primalDart_injective
    {A E : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    (RS : RotationSystem A E) (injective : Function.Injective (primalDart RS)) :
    Function.Injective RS.endpoints := by
  intro e f same
  obtain ⟨d,ed⟩ := exists_dart RS e
  obtain ⟨c,fc⟩ := exists_dart RS f
  have pairs := same
  rw [RS.endpoints_eq_pair_of_mem (RS.mem_dartsOn.mpr ed),
    RS.endpoints_eq_pair_of_mem (RS.mem_dartsOn.mpr fc)] at pairs
  have sets := congrArg (fun s : Finset A => (s : Set A)) pairs
  simp only [Finset.coe_pair] at sets
  rcases Set.pair_eq_pair_iff.mp sets with ⟨a,b⟩ | ⟨a,b⟩
  · have darts : d = c := injective (SimpleGraph.Dart.ext _ _ (Prod.ext a b))
    exact ed.symm.trans ((congrArg RS.edgeOf darts).trans fc)
  · have darts : d = RS.alpha c := injective (by
      apply SimpleGraph.Dart.ext
      exact Prod.ext a (by simpa only [primalDart_snd,RotationSystem.alpha_involutive] using b))
    rw [darts,RS.edge_alpha] at ed
    exact ed.symm.trans fc

/-- Original endpoint simplicity and cyclic-five connectivity supply
endpoint simplicity of the literal smaller path map. -/
theorem smaller_simple
    (simple : Function.Injective (L0ExteriorConnectivity.expanded O).endpoints)
    (cubic : (L0ExteriorConnectivity.expanded O).IsCubic)
    (cyclic : CyclicallyFiveEdgeConnected (L0ExteriorConnectivity.graph O)) :
    Function.Injective (source O).endpoints := by
  let data := graphData (L0ExteriorConnectivity.expanded O) simple
  have regular := L0ExteriorConnectivity.original_regular O simple cubic
  obtain ⟨triangles,_⟩ := girth_of_cyclicallyFive data regular cyclic
    (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  exact endpoints_injective_of_primalDart_injective (source O)
    (smaller_primalDart_injective O simple triangles)

section PhysicalTransport
variable {A J P W K Q : Type}
  {T : PortTangle A J P} {U : PortTangle W K Q}
  (e : PortTangleKempeIsomorphism.Iso T U)

theorem connected_map (c : Coloring T) (pair : TaitColorPair) {d f : J ⊕ P}
    (connected : KempeConnected T c pair d f) :
    KempeConnected U (e.map c) pair (e.darts d) (e.darts f) := by
  induction connected with
  | rel d f step =>
    apply Relation.EqvGen.rel
    refine ⟨?_,?_,?_⟩
    · simpa only [pairActiveDart,PortTangleKempeIsomorphism.Iso.map_dart] using step.1
    · simpa only [pairActiveDart,PortTangleKempeIsomorphism.Iso.map_dart] using step.2.1
    · rcases step.2.2 with same | ⟨i,rfl,rfl⟩
      · exact .inl ((e.vert d).symm.trans ((congrArg e.vertex same).trans (e.vert f)))
      · exact .inr ⟨e.interior i,rfl,congrArg Sum.inl (e.alpha i)⟩
  | refl d => exact .refl _
  | symm d f h ih => exact .symm _ _ ih
  | trans d f g h k ih ik => exact .trans _ _ _ ih ik

theorem physical_mate_map [Fintype A] [Fintype J] [Fintype P]
    [Fintype W] [Fintype K] [Fintype Q]
    [DecidableEq A] [DecidableEq J] [DecidableEq P]
    [DecidableEq W] [DecidableEq K] [DecidableEq Q]
    (ct : GoertzelV24PortTangleCutParity.IsCubic T)
    (cu : GoertzelV24PortTangleCutParity.IsCubic U)
    (c : Coloring T) (proper : IsProper c) (pair : TaitColorPair) (p : P) :
    physicalMate U cu (e.map c) (e.proper c proper) pair (e.boundary p) =
      e.boundary (physicalMate T ct c proper pair p) := by
  have active (q : P) : pairActiveDart (e.map c) pair (.inr (e.boundary q)) ↔
      pairActiveDart c pair (.inr q) := by
    change pairActiveColor pair ((e.map c).color (e.darts (.inr q))) ↔ _
    rw [PortTangleKempeIsomorphism.Iso.map_dart]
    rfl
  by_cases hp : pairActiveDart c pair (.inr p)
  · have data := (physicalMate_eq_iff_of_active T ct c proper pair p
      (physicalMate T ct c proper pair p) hp).mp rfl
    apply (physicalMate_eq_iff_of_active U cu (e.map c) (e.proper c proper) pair
      (e.boundary p) _ ((active p).mpr hp)).mpr
    exact ⟨e.boundary.injective.ne data.1,(active _).mpr data.2.1,
      connected_map e c pair data.2.2⟩
  · rw [physicalMate_eq_self_of_inactive T ct c proper pair p hp,
      physicalMate_eq_self_of_inactive U cu (e.map c) (e.proper c proper) pair
        (e.boundary p) (fun h => hp ((active p).mp h))]

end PhysicalTransport

section Shore
variable (simple : Function.Injective (source O).endpoints)

local instance smallerAdj : DecidableRel (rotationPrimalGraph (source O)).Adj := Classical.decRel _
abbrev backed := (graphData (source O) simple).toRotationSystem
def keepCore : V ⊕ Fin 4 → Prop | .inl _ => False | .inr _ => True
def keepOutside : V ⊕ Fin 4 → Prop | .inl _ => True | .inr _ => False

def coreVertices : Fin 4 ≃ {v : V ⊕ Fin 4 // keepCore v} :=
  Equiv.ofBijective (fun v => ⟨.inr v,trivial⟩) ⟨by
    intro v w equal
    exact Sum.inr.inj (congrArg Subtype.val equal),by
    rintro ⟨v,h⟩
    cases v with
    | inl v => exact h.elim
    | inr v => exact ⟨v,rfl⟩⟩

def coreDarts : OldD ≃ RetainedDart (backed O simple) keepCore :=
  Equiv.ofBijective
    (fun d => ⟨L0SewnShoreIso.allDarts O simple (.inr d),by
      rw [L0SewnShoreIso.inside_vertex]
      trivial⟩) ⟨by
    intro d f equal
    exact Sum.inr.inj ((L0SewnShoreIso.allDarts O simple).injective
      (congrArg Subtype.val equal)),by
    rintro ⟨d,h⟩
    obtain ⟨x|x,equal⟩ := (L0SewnShoreIso.allDarts O simple).surjective d
    · rw [← equal,L0SewnShoreIso.outside_vertex] at h
      exact h.elim
    · exact ⟨x,Subtype.ext equal⟩⟩

def coreRoot : RetainedDart (backed O simple) keepCore := coreDarts O simple (.inr 0)
def exteriorRoot : RetainedDart (backed O simple) keepOutside :=
  ⟨L0SewnShoreIso.allDarts O simple (.inl (.inr 0)),by
    rw [L0SewnShoreIso.outside_vertex]
    trivial⟩

theorem coreInternal (i : OldI) : keepCore ((backed O simple).vertOf
    ((backed O simple).alpha (coreDarts O simple (.inl i)).val)) := by
  have ha : (backed O simple).alpha (coreDarts O simple (.inl i)).val =
      L0SewnShoreIso.allDarts O simple (.inr (.inl (tree.interiorAlpha i))) :=
    (primalDartEquiv_alpha (source O) simple (composeDartEquiv (.inr (.inl i)))).symm
  rw [ha,L0SewnShoreIso.inside_vertex]
  trivial

theorem coreBoundary (p : Fin 6) : ¬keepCore ((backed O simple).vertOf
    ((backed O simple).alpha (coreDarts O simple (.inr p)).val)) := by
  have ha : (backed O simple).alpha (coreDarts O simple (.inr p)).val =
      L0SewnShoreIso.allDarts O simple (.inl (.inr p)) :=
    (primalDartEquiv_alpha (source O) simple (composeDartEquiv (.inr (.inr p)))).symm
  rw [ha,L0SewnShoreIso.outside_vertex]
  exact id

def coreIso : OpenTangleIsomorphism.Iso tree
    (ofVertexSide (backed O simple) keepCore (coreRoot O simple)) := by
  apply OpenTangleIsomorphism.ofRetainedDarts tree (backed O simple) keepCore
    (coreRoot O simple) coreVertices (coreDarts O simple) (coreInternal O simple) (coreBoundary O simple)
  · intro i
    exact primalDartEquiv_alpha (source O) simple (composeDartEquiv (.inr (.inl i)))
  · intro d
    apply Subtype.ext
    change Sum.inr (tree.vertOf d) = (backed O simple).vertOf
      (L0SewnShoreIso.allDarts O simple (.inr d))
    rw [L0SewnShoreIso.inside_vertex]
    cases d <;> rfl
  · intro d
    apply Subtype.ext
    change primalDartEquiv (source O) simple (composeDartEquiv (.inr (tree.rho d))) =
      (backed O simple).rho (primalDartEquiv (source O) simple (composeDartEquiv (.inr d)))
    have raw : composeDartEquiv (.inr (tree.rho d)) =
        (source O).rho (composeDartEquiv (.inr d)) := by
      change composeDartEquiv (.inr (tree.rho d)) =
        composeDartEquiv ((Equiv.sumCongr O.rho tree.rho)
          (composeDartEquiv.symm (composeDartEquiv (.inr d))))
      rw [Equiv.symm_apply_apply]
      rfl
    exact (congrArg (primalDartEquiv (source O) simple) raw).trans
      (primalDartEquiv_rho (source O) simple (composeDartEquiv (.inr d)))

def coreBoundaryData : CyclicBondBoundaryData (backed O simple) keepCore where
  length := 6
  two_le_length := by decide
  order := (coreIso O simple).boundary
  successor_eq := by
    have code := (coreIso O simple).returnCode
    rw [OpenTangleVertexSideReturn.returnCode_eq] at code
    apply Equiv.ext
    intro b
    obtain ⟨p,rfl⟩ := (coreIso O simple).boundary.surjective b
    have result := congrArg (fun f => f ((coreIso O simple).boundary p)) code
    simpa only [Equiv.permCongr_apply,Equiv.symm_apply_apply,tree_return,finRotate_apply] using result

def exteriorIso : PortTangleKempeIsomorphism.Iso (outside O)
    (ofOpenTangleData (ofVertexSide (backed O simple) keepOutside (exteriorRoot O simple))) :=
  L0SewnShoreIso.iso O simple keepOutside (fun _ => trivial) (fun _ => id) (exteriorRoot O simple)

include simple in
/-- The connected literal path supplies all six boundary coordinates;
the complete exterior field is transported through the same dart map. -/
theorem exterior_noncrossing
    (sphere : BridgelessSphericalCubicMapData (source O))
    (c : Coloring (outside O)) (proper : IsProper c) (pair : TaitColorPair) :
    IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
      (L0AffectedClosedComponent.exteriorCubic O sphere) c proper pair) := by
  let data := graphData (source O) simple
  let rs := data.toRotationSystem
  let e := exteriorIso O simple
  have backedSphere : BridgelessSphericalCubicMapData rs :=
    RotationSystemExactTransport.mapClass (source O) rs
      (primalDartEquiv (source O) simple) (Equiv.refl _)
      (primalDartEquiv_alpha (source O) simple) (fun _ => rfl)
      (primalDartEquiv_rho (source O) simple) sphere
  have two := GoertzelV24BridgelessFaceTwoSided.BridgelessSphericalCubicMapData.orbitFacesTwoSided
    rs backedSphere
  have connected := OpenTangleVertexSideReturn.induce_connected rs keepCore
    (coreRoot O simple) ((coreIso O simple).connected tree_connected)
  have coreConnected : ((rotationPrimalGraph (source O)).induce {v | keepCore v}).Connected := by
    have same : rotationPrimalGraph rs = rotationPrimalGraph (source O) :=
      GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq
        (rotationPrimalGraph (source O)) data
    rwa [same] at connected
  have complement : (fun v : V ⊕ Fin 4 => ¬keepCore v) = keepOutside := by
    funext v
    apply propext
    cases v <;> simp [keepCore,keepOutside]
  have reading (p : Fin 6) : (e.boundary p).val.val =
      rs.alpha ((coreBoundaryData O simple).order p).val.val := by
    exact primalDartEquiv_alpha (source O) simple (composeDartEquiv (.inr (.inr p)))
  have result := ComplementaryShoreKempeNoncrossing.physical_mate_in_opposite_coordinates data
    keepCore two
    (orbitFaceInteriorDual_connected rs backedSphere.spherical.cubic
      backedSphere.primalConnected backedSphere.vertexRotationCyclic)
    sphere.primalConnected backedSphere.spherical backedSphere.spherical.cubic
    backedSphere.vertexRotationCyclic coreConnected (coreBoundaryData O simple)
    keepOutside complement e.boundary reading (exteriorRoot O simple) (e.map c) (e.proper c proper) pair
  let cu := Compositional.CyclicBoundaryMatching.isCubic_vertexSidePortTangle data keepOutside
    (exteriorRoot O simple) backedSphere.spherical.cubic
  have matching : Compositional.BoundaryKempeSwitch.physicalMateInCoordinates e.boundary
      (ofOpenTangleData (ofVertexSide rs keepOutside (exteriorRoot O simple))) cu
      (e.map c) (e.proper c proper) pair =
      orderedPhysicalMate (Equiv.refl _) (outside O)
        (L0AffectedClosedComponent.exteriorCubic O sphere) c proper pair := by
    funext p
    change e.boundary.symm (physicalMate _ cu (e.map c) (e.proper c proper) pair (e.boundary p)) = _
    rw [physical_mate_map e (L0AffectedClosedComponent.exteriorCubic O sphere) cu c proper pair p]
    simp only [Equiv.symm_apply_apply]
    rfl
  rw [matching] at result
  exact result

end Shore

open GoertzelV24FaceOrbitIncidence GoertzelV24OrbitFaceTwoSided
open L0MinimumMarkedRegion L0PhysicalCircuitCount
open L0SewnCircuitCount (pathColors)
open L0ClosedCycleSourceLift (observedEdge)
open PortTangleKempeHistory
open NestedKempeRegionExchange PortTangleCircuitMultigraph

/-- A permanently trapped class in a literal original pentagon-pair map
supplies an essential escaping exchange. All smaller-map geometry and
all physical noncrossing guards follow from the original map. This does
not assert that the escaping exchange reaches the finishing domain. -/
theorem original_trapped_class_supplies_essential_escaping_exchange
    (simple : Function.Injective (L0ExteriorConnectivity.expanded O).endpoints)
    (sphere : BridgelessSphericalCubicMapData (L0ExteriorConnectivity.expanded O))
    (cyclic : CyclicallyFiveEdgeConnected (L0ExteriorConnectivity.graph O))
    (initial : Coloring (outside O)) (base : OrbitFace (source O))
    (proper : IsProper initial)
    (trapped : ∀ last, History (outside O) initial last → ¬ L0RimCoclosure.Ready (word last)) :
    ∃ w : Witness O initial base,
      (∀ next : Witness O initial base, w.faces.card ≤ next.faces.card) ∧
      ∃ pair : TaitColorPair, ∃ i : I, ∃ active : pairActiveDart w.field pair (.inl i),
        pair ≠ .redBlue ∧
        (∀ p, ¬ KempeConnected (outside O) w.field pair (.inl i) (.inr p)) ∧
        observedEdge O (.inl i) ∈ w.full.kempeComponentSet red blue w.component ∧
        (∃ off : V, (circuit (outside O) w.field pair).Reach ((outside O).vert (.inl i)) off ∧
          ¬ L0MarkedSwitchSupport.markedVertices (outside O) w.field off) ∧
        ∃ Y : (w.full.bicoloredSubgraph pair.colors.1 pair.colors.2).ConnectedComponent,
          (∀ x, (w.full.swapOnKempeComponent pair.colors.1 pair.colors.2 Y)
            ((source O).edgeOf (composeDartEquiv x)) =
            Sum.elim (L0JointCycleSwitch.componentSwitch (outside O) w.field pair (.inl i) active).color
              (FullereneL0ColourContract.oldField (fieldWord w.after) pathColors).color x) ∧
          ∃ F : Finset (OrbitFace (source O)),
            F.Nonempty ∧ base ∉ F ∧
            (∀ d, (source O).edgeOf d ∈ w.full.kempeComponentSet pair.colors.1 pair.colors.2 Y ↔
              Separates (source O) F d) ∧ ¬ F ⊆ w.faces ∧
            Even ((source O).vertexSideEdgeBoundary
              (KempeJunctionCutParity.vertices (source O) w.full red blue w.component ∩
               KempeJunctionCutParity.vertices (source O) w.full pair.colors.1 pair.colors.2 Y)).card ∧
            ((source O).vertexSideEdgeBoundary
              (KempeJunctionCutParity.vertices (source O) w.full red blue w.component ∩
               KempeJunctionCutParity.vertices (source O) w.full pair.colors.1 pair.colors.2 Y)).card ≠ 5 := by
  have smaller := (L0ExteriorConnectivity.smaller_geometry O simple sphere cyclic).2.1
  have smallerSimple := smaller_simple O simple sphere.spherical.cubic cyclic
  exact L0MinimumMarkedRegion.trapped_class_supplies_essential_escaping_exchange
    O initial base smallerSimple smaller
    (GoertzelV24BridgelessFaceTwoSided.BridgelessSphericalCubicMapData.orbitFacesTwoSided
      (source O) smaller) proper (exterior_noncrossing O smallerSimple smaller) trapped

end
end Mettapedia.GraphTheory.FourColor.L0OriginalMinimumSupply
