import Mettapedia.GraphTheory.FourColor.KempeFaceRegionConnectivity
import Mettapedia.GraphTheory.FourColor.L0ClosedCycleSourceLift
import Mettapedia.GraphTheory.FourColor.L0JointFaceExchange
import Mettapedia.GraphTheory.FourColor.KempeJunctionCutParity
import Mettapedia.GraphTheory.FourColor.KempeBoundaryRigidity
import Mettapedia.GraphTheory.FourColor.L0EssentialClosedComponent

/-! # A minimum marked side in the actual exterior Kempe class

Permanent avoidance supplies a canonical reached field. Its complete source
colouring supplies the marked component and its connected facial shores.
Natural-number minimization ranges over all physically reachable canonical
fields, retaining the actual histories and complete source readings.
-/

namespace Mettapedia.GraphTheory.FourColor.L0MinimumMarkedRegion

open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open GoertzelV24PortTangleGluing.PortTangle GoertzelV24PortTangleCutParity
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PhysicalKempeNoncrossingClosure GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open L0PhysicalCircuitCount PortTangleKempeHistory NestedKempeRegionExchange
open L0CanonicalObstruction L0RimCoclosure
open L0SewnCircuitCount (source outside pathColors)
open L0ClosedCycleSourceLift (observedEdge)
open PortTangleCircuitMultigraph GoertzelV24PortTanglePrimalKempeGraph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))
  (initial : Coloring (outside O)) (base : OrbitFace (source O))

/-- A literal reached field, its compatible source witness and one exact
marked side. The colouring history may use all pairs, leave the smaller
path domain and pass through arbitrary intermediate boundary words. -/
structure Witness where
  after : Bool
  field : Coloring (outside O)
  proper : IsProper field
  reached : History (outside O) initial field
  shape : word field = fieldWord after
  full : (source O).EdgeColoring Color
  tait : (source O).IsTaitEdgeColoring full
  read : ∀ x, full ((source O).edgeOf (composeDartEquiv x)) =
    Sum.elim field.color (FullereneL0ColourContract.oldField (fieldWord after) pathColors).color x
  component : (full.bicoloredSubgraph red blue).ConnectedComponent
  rootIn : observedEdge O (.inr 0) ∈ full.kempeComponentSet red blue component
  faces : Finset (OrbitFace (source O))
  baseOutside : base ∉ faces
  nonempty : faces.Nonempty
  boundary : ∀ d, (source O).edgeOf d ∈ full.kempeComponentSet red blue component ↔
    Separates (source O) faces d
  inside : ((RotationFaceDual.graph (source O)).induce {f | f ∈ faces}).Connected
  outside : ((RotationFaceDual.graph (source O)).induce {f | f ∉ faces}).Connected

/-- If every region edge has an endpoint on the marked component, fixing
its colours and the exterior leaves no alternative proper source field. This applies
to arbitrary recolouring histories through their endpoints. Spanning is a
geometric condition on this particular witness, not supplied for every
minimum by the native hypotheses. -/
theorem boundary_spanning_rechoice_eq (cubic : (source O).IsCubic)
    (w : Witness O initial base)
    (spanning : ∀ e ∈ FaceRegionDegree.edges (source O) w.faces,
      ∃ v ∈ (source O).endpoints e,
        v ∈ KempeJunctionCutParity.vertices (source O) w.full red blue w.component)
    (D : (source O).EdgeColoring Color) (taitD : (source O).IsTaitEdgeColoring D)
    (fixedBoundary : ∀ e ∈ w.full.kempeComponentSet red blue w.component, D e = w.full e)
    (fixedOutside : ∀ e, e ∉ FaceRegionDegree.edges (source O) w.faces → D e = w.full e) :
    D = w.full :=
  KempeBoundaryRigidity.patch_field_unique (source O) cubic w.full D w.tait taitD
    w.component _ spanning fixedBoundary fixedOutside

/-- The primal cut at the common vertices of the marked component and
any cross-pair component has even size. These are whole actual components
of the same complete source field. -/
theorem marked_exchange_boundary_even (cubic : (source O).IsCubic)
    (w : Witness O initial base) (pair : TaitColorPair) (cross : pair ≠ .redBlue)
    (Y : (w.full.bicoloredSubgraph pair.colors.1 pair.colors.2).ConnectedComponent) :
    Even ((source O).vertexSideEdgeBoundary
      (KempeJunctionCutParity.vertices (source O) w.full red blue w.component ∩
       KempeJunctionCutParity.vertices (source O) w.full pair.colors.1 pair.colors.2 Y)).card := by
  cases pair with
  | redBlue => exact (cross rfl).elim
  | redPurple =>
    exact KempeJunctionCutParity.even_common_boundary (source O) cubic w.full w.tait
      red blue red purple red red_ne_zero w.component Y (.inl rfl) (.inl rfl)
  | bluePurple =>
    exact KempeJunctionCutParity.even_common_boundary (source O) cubic w.full w.tait
      red blue blue purple blue blue_ne_zero w.component Y (.inr rfl) (.inl rfl)

private theorem rb_valid : ValidColorPair red blue := by
  unfold ValidColorPair
  decide +kernel

/-- Every reached canonical field supplies a witness; the component and
both connected sides are reconstructed from its actual source colouring. -/
theorem of_reached_canonical
    (injective : Function.Injective (source O).endpoints)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (two : OrbitFacesTwoSided (source O))
    (c : Coloring (outside O)) (cp : IsProper c)
    (reached : History (outside O) initial c) (after : Bool)
    (shape : word c = fieldWord after) : Nonempty (Witness O initial base) := by
  obtain ⟨C,hC,read⟩ := L0ClosedComponentSupply.complete O c cp after shape
  have active : C (observedEdge O (.inr 0)) = red ∨ C (observedEdge O (.inr 0)) = blue := by
    rw [read (.inl (.inr 0))]
    change word c 0 = red ∨ word c 0 = blue
    rw [shape]
    cases after
    · exact .inr rfl
    · exact .inl rfl
  let K := (C.bicoloredSubgraph red blue).connectedComponentMk ⟨observedEdge O (.inr 0),active⟩
  have rootIn : observedEdge O (.inr 0) ∈ C.kempeComponentSet red blue K :=
    C.mem_kempeComponentSet_self active
  obtain ⟨A,baseOutside,nonempty,boundary,inside,outside⟩ :=
    KempeFaceRegionConnectivity.exists_component_region injective sphere two C hC rb_valid K base
  exact ⟨⟨after,c,cp,reached,shape,C,hC,read,K,rootIn,A,baseOutside,nonempty,boundary,inside,outside⟩⟩

/-- Minimization is over complete witnesses in the actual exterior class,
not over independent boundary possibilities or successful repairs. -/
theorem minimum_of_nonempty (inhabited : Nonempty (Witness O initial base)) :
    ∃ w : Witness O initial base, ∀ next : Witness O initial base,
      w.faces.card ≤ next.faces.card := by
  classical
  have existsSize : ∃ n : Nat, ∃ w : Witness O initial base, w.faces.card = n := by
    obtain ⟨w⟩ := inhabited
    exact ⟨w.faces.card,w,rfl⟩
  obtain ⟨w,size⟩ := Nat.find_spec existsSize
  refine ⟨w,fun next => ?_⟩
  rw [size]
  exact Nat.find_min' existsSize ⟨next,rfl⟩

/-- No minimum or favourable field is assumed. The allegedly blocked
class itself supplies the canonical seed and the geometric minimum. -/
theorem trapped_class_supplies_minimum
    (injective : Function.Injective (source O).endpoints)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (two : OrbitFacesTwoSided (source O)) (proper : IsProper initial)
    (noncrossing : ∀ (c : Coloring (outside O)) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (L0AffectedClosedComponent.exteriorCubic O sphere) c hc pair))
    (trapped : ∀ last, History (outside O) initial last → ¬ L0RimCoclosure.Ready (word last)) :
    ∃ w : Witness O initial base, ∀ next : Witness O initial base,
      w.faces.card ≤ next.faces.card := by
  obtain ⟨c,cp,reached,shape,_,_⟩ := L0CanonicalSourceField.trapped_class_supplies_source_field
    (outside O) (L0AffectedClosedComponent.exteriorCubic O sphere) initial proper noncrossing trapped
  exact minimum_of_nonempty O initial base
    (of_reached_canonical O initial base injective sphere two c cp reached false shape)

/-- A marked-pair recolouring preserves the whole marked component and
its original facial shores, even when the canonical boundary word changes. -/
theorem transport_same_pair (w : Witness O initial base)
    (next : Coloring (outside O)) (proper : IsProper next)
    (reached : History (outside O) initial next) (after : Bool)
    (shape : word next = fieldWord after)
    (D : (source O).EdgeColoring Color) (tait : (source O).IsTaitEdgeColoring D)
    (read : ∀ x, D ((source O).edgeOf (composeDartEquiv x)) =
      Sum.elim next.color (FullereneL0ColourContract.oldField (fieldWord after) pathColors).color x)
    (partialSwap : ∀ e, D e = w.full e ∨ D e = Equiv.swap red blue (w.full e)) :
    ∃ v : Witness O initial base, v.field = next ∧ v.after = after ∧ v.faces = w.faces := by
  have activeSet : w.full.bicoloredSet red blue = D.bicoloredSet red blue := by
    ext e
    change (w.full e = red ∨ w.full e = blue) ↔ (D e = red ∨ D e = blue)
    rcases partialSwap e with h | h
    · rw [h]
    · rw [h]
      simp only [Equiv.swap_apply_eq_iff,Equiv.swap_apply_left,Equiv.swap_apply_right]
      exact Or.comm
  obtain ⟨L,same⟩ := w.full.exists_kempeComponentSet_eq_of_bicoloredSet_eq D activeSet w.component
  have rootIn : observedEdge O (.inr 0) ∈ D.kempeComponentSet red blue L := same.symm ▸ w.rootIn
  have boundary : ∀ d, (source O).edgeOf d ∈ D.kempeComponentSet red blue L ↔
      Separates (source O) w.faces d := by rw [same]; exact w.boundary
  exact ⟨⟨after,next,proper,reached,shape,D,tait,read,L,rootIn,w.faces,w.baseOutside,
    w.nonempty,boundary,w.inside,w.outside⟩,rfl,rfl,rfl⟩

/-- Any boundary-free union of current red/blue components can be switched
without moving the marked component or either of its facial shores. The
complete source colouring is reconstructed from the same literal path.
There is no restriction on the number or length of selected components. -/
theorem closed_phase (w : Witness O initial base)
    (selected : I ⊕ Fin 6 → Prop) [DecidablePred selected]
    (region : KempeRegion (outside O) w.field .redBlue selected)
    (closed : ∀ p, ¬ selected (.inr p)) :
    ∃ v : Witness O initial base,
      v.field = switchRegion (outside O) w.field .redBlue selected region ∧
      v.after = w.after ∧ v.faces = w.faces := by
  let next := switchRegion (outside O) w.field .redBlue selected region
  have proper : IsProper next :=
    switchRegion_isProper (outside O) w.field w.proper .redBlue selected region
  have step : History (outside O) w.field next := .step (.nil w.field) .redBlue selected region
  have reached := History.trans (outside O) w.reached step
  have shape : word next = fieldWord w.after := by
    have same : word next = word w.field := by
      funext p
      exact switchRegion_color_of_not_mem (outside O) w.field .redBlue selected region (closed p)
    exact same.trans w.shape
  obtain ⟨D,tait,read⟩ := L0ClosedComponentSupply.complete O next proper w.after shape
  have exterior : ∀ x, next.color x = w.field.color x ∨
      next.color x = Equiv.swap red blue (w.field.color x) := by
    intro x
    by_cases hx : selected x
    · refine .inr ?_
      rw [show next = switchRegion (outside O) w.field .redBlue selected region from rfl,
        switchRegion_color_of_mem (outside O) w.field .redBlue selected region hx]
      change Color.swap red blue (w.field.color x) = Equiv.swap red blue (w.field.color x)
      by_cases ha : w.field.color x = red
      · simp [ha]
      · by_cases hb : w.field.color x = blue
        · simp [hb]
        · simp [Color.swap,Equiv.swap_apply_def,ha,hb]
    · exact .inl (switchRegion_color_of_not_mem (outside O) w.field .redBlue selected region hx)
  have partialSwap : ∀ e, D e = w.full e ∨ D e = Equiv.swap red blue (w.full e) :=
    RotationPartialSwapParity.partialSwap_of_readings _ (L0ClosedComponentSupply.source_edge_surjective O)
      w.full D _ _ red blue w.read read
      (RotationPartialSwapParity.sum_partialSwap _ _ _ _ red blue exterior (fun _ => .inl rfl))
  exact transport_same_pair O initial base w next proper reached w.after shape D tait read partialSwap

/-- Permanent avoidance forces the actual three matchings in every
canonical witness. The matching is observed in its complete reached field. -/
theorem forced_mates
    (sphere : BridgelessSphericalCubicMapData (source O))
    (noncrossing : ∀ (c : Coloring (outside O)) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (L0AffectedClosedComponent.exteriorCubic O sphere) c hc pair))
    (trapped : ∀ last, History (outside O) initial last → ¬ L0RimCoclosure.Ready (word last))
    (w : Witness O initial base) (pair : TaitColorPair) :
    physicalMate (outside O) (L0AffectedClosedComponent.exteriorCubic O sphere)
      w.field w.proper pair = fieldMate w.after pair := by
  have avoids : ∀ last, History (outside O) w.field last → ¬ L0RimCoclosure.Ready (word last) :=
    fun last tail => trapped last (History.trans (outside O) w.reached tail)
  cases afterEq : w.after
  · have shape : word w.field = L0CanonicalObstruction.exteriorWord false := by
      simpa only [afterEq,fieldWord,Bool.false_eq_true,ite_false] using w.shape
    exact L0CanonicalObstruction.physical_mate_forced (outside O)
      (L0AffectedClosedComponent.exteriorCubic O sphere) w.field w.proper false shape pair
      (noncrossing w.field w.proper pair) avoids
  · have shape : word w.field = L0CanonicalExchangeLocks.exchangeWord false := by
      simpa only [afterEq,fieldWord,ite_true] using w.shape
    exact L0CanonicalExchangeLocks.exchange_mate_forced (outside O)
      (L0AffectedClosedComponent.exteriorCubic O sphere) w.field w.proper false shape pair
      (noncrossing w.field w.proper pair) avoids

private theorem path_partial : ∀ after x,
    (FullereneL0ColourContract.oldField (fieldWord (!after)) pathColors).color x =
        (FullereneL0ColourContract.oldField (fieldWord after) pathColors).color x ∨
    (FullereneL0ColourContract.oldField (fieldWord (!after)) pathColors).color x =
      Equiv.swap red blue ((FullereneL0ColourContract.oldField (fieldWord after) pathColors).color x) := by
  decide +kernel

/-- The marked switch supplies the opposite canonical reading with the
same marked side. Thus it preserves a minimum chosen over both readings. -/
theorem marked_partner
    (sphere : BridgelessSphericalCubicMapData (source O))
    (noncrossing : ∀ (c : Coloring (outside O)) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (L0AffectedClosedComponent.exteriorCubic O sphere) c hc pair))
    (trapped : ∀ last, History (outside O) initial last → ¬ L0RimCoclosure.Ready (word last))
    (w : Witness O initial base) :
    ∃ v : Witness O initial base,
      v.field = L0CanonicalExchangeLocks.sourceSwitch (outside O)
        (L0AffectedClosedComponent.exteriorCubic O sphere) w.field w.proper false ∧
      v.after = !w.after ∧ v.faces = w.faces := by
  let cubic := L0AffectedClosedComponent.exteriorCubic O sphere
  have mate : physicalMate (outside O) cubic w.field w.proper .redBlue 0 = 5 := by
    have forced := congrFun (forced_mates O initial base sphere noncrossing trapped w .redBlue) 0
    have atZero : fieldMate w.after .redBlue 0 = 5 := by cases w.after <;> rfl
    exact forced.trans atZero
  let next := L0CanonicalExchangeLocks.sourceSwitch (outside O) cubic w.field w.proper false
  have step := L0CanonicalExchangeLocks.source_switch_history (outside O) cubic w.field w.proper false
  have reached := History.trans (outside O) w.reached step
  have proper := History.isProper (outside O) step w.proper
  have shape : word next = fieldWord (!w.after) := by
    change word (boundarySwitch (outside O) w.field .redBlue
      {0,physicalMate (outside O) cubic w.field w.proper .redBlue 0}) = _
    rw [boundarySwitch_word (outside O) cubic w.field w.proper .redBlue _
      (paired_closed _ (physicalMate_involutive (outside O) cubic w.field w.proper .redBlue) 0),
      w.shape,mate]
    have finite : ∀ after, rawSwap (fieldWord after) .redBlue {0,5} = fieldWord (!after) := by
      decide +kernel
    exact finite w.after
  obtain ⟨D,tait,read⟩ := L0ClosedComponentSupply.complete O next proper (!w.after) shape
  have partialSwap : ∀ e, D e = w.full e ∨ D e = Equiv.swap red blue (w.full e) :=
    RotationPartialSwapParity.partialSwap_of_readings _ (L0ClosedComponentSupply.source_edge_surjective O)
      w.full D _ _ red blue w.read read
      (RotationPartialSwapParity.sum_partialSwap _ _ _ _ red blue
        (L0ClosedComponentSupply.source_switch_pointwise O cubic w.field w.proper) (path_partial w.after))
  exact transport_same_pair O initial base w next proper reached (!w.after) shape D tait read partialSwap

/-- Every boundary-free red/blue phase and its marked partner retain the
same minimum. Permanent avoidance supplies all three matching constraints
in both complete fields; none is an independently selected boundary option. -/
theorem closed_phase_and_partner_at_minimum
    (sphere : BridgelessSphericalCubicMapData (source O))
    (noncrossing : ∀ (c : Coloring (outside O)) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (L0AffectedClosedComponent.exteriorCubic O sphere) c hc pair))
    (trapped : ∀ last, History (outside O) initial last → ¬ L0RimCoclosure.Ready (word last))
    (w : Witness O initial base)
    (minimal : ∀ next : Witness O initial base, w.faces.card ≤ next.faces.card)
    (selected : I ⊕ Fin 6 → Prop) [DecidablePred selected]
    (region : KempeRegion (outside O) w.field .redBlue selected)
    (closed : ∀ p, ¬ selected (.inr p)) :
    ∃ v u : Witness O initial base,
      v.field = switchRegion (outside O) w.field .redBlue selected region ∧
      u.field = L0CanonicalExchangeLocks.sourceSwitch (outside O)
        (L0AffectedClosedComponent.exteriorCubic O sphere) v.field v.proper false ∧
      v.after = w.after ∧ u.after = !w.after ∧
      v.faces = w.faces ∧ u.faces = w.faces ∧
      (∀ next : Witness O initial base, v.faces.card ≤ next.faces.card) ∧
      (∀ next : Witness O initial base, u.faces.card ≤ next.faces.card) ∧
      (∀ pair, physicalMate (outside O) (L0AffectedClosedComponent.exteriorCubic O sphere)
        v.field v.proper pair = fieldMate v.after pair) ∧
      (∀ pair, physicalMate (outside O) (L0AffectedClosedComponent.exteriorCubic O sphere)
        u.field u.proper pair = fieldMate u.after pair) := by
  obtain ⟨v,fieldV,afterV,facesV⟩ := closed_phase O initial base w selected region closed
  obtain ⟨u,fieldU,afterU,facesU⟩ := marked_partner O initial base sphere noncrossing trapped v
  have sameU : u.faces = w.faces := facesU.trans facesV
  refine ⟨v,u,fieldV,fieldU,afterV,afterU.trans (congrArg Bool.not afterV),facesV,sameU,
    ?_,?_,forced_mates O initial base sphere noncrossing trapped v,
    forced_mates O initial base sphere noncrossing trapped u⟩
  · intro next
    rw [facesV]
    exact minimal next
  · intro next
    rw [sameU]
    exact minimal next

/-- At a class minimum, every actual boundary-neutral cross-pair component
meeting the marked component must escape its selected facial side. The
source switch, next complete field and its history are all reconstructed
from that exterior operation. No progressing exchange is assumed. -/
theorem minimum_rejects_nested_exchange
    (injective : Function.Injective (source O).endpoints)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (two : OrbitFacesTwoSided (source O))
    (w : Witness O initial base)
    (minimal : ∀ next : Witness O initial base, w.faces.card ≤ next.faces.card)
    (pair : TaitColorPair) (cross : pair ≠ .redBlue) (i : I)
    (active : pairActiveDart w.field pair (.inl i))
    (noPort : ∀ p, ¬ KempeConnected (outside O) w.field pair (.inl i) (.inr p))
    (shared : observedEdge O (.inl i) ∈ w.full.kempeComponentSet red blue w.component) :
    ∃ Y : (w.full.bicoloredSubgraph pair.colors.1 pair.colors.2).ConnectedComponent,
      (∀ x, (w.full.swapOnKempeComponent pair.colors.1 pair.colors.2 Y)
        ((source O).edgeOf (composeDartEquiv x)) =
        Sum.elim (L0JointCycleSwitch.componentSwitch (outside O) w.field pair (.inl i) active).color
          (FullereneL0ColourContract.oldField (fieldWord w.after) pathColors).color x) ∧
      ∀ F : Finset (OrbitFace (source O)),
        (∀ d, (source O).edgeOf d ∈ w.full.kempeComponentSet pair.colors.1 pair.colors.2 Y ↔
          Separates (source O) F d) → ¬ F ⊆ w.faces := by
  classical
  let next := L0JointCycleSwitch.componentSwitch (outside O) w.field pair (.inl i) active
  have step := L0JointCycleSwitch.componentSwitch_history (outside O) w.field pair (.inl i) active
  have reached := History.trans (outside O) w.reached step
  have proper := History.isProper (outside O) step w.proper
  have wordFixed : word next = word w.field :=
    L0JointCycleSwitch.componentSwitch_boundary (outside O) w.field pair (.inl i) active noPort
  have shape : word next = fieldWord w.after := wordFixed.trans w.shape
  obtain ⟨D,taitD,readD⟩ := L0ClosedComponentSupply.complete O next proper w.after shape
  obtain ⟨Y,changed,swapped⟩ := L0ClosedCycleSourceLift.closed_component_is_single_source_switch
    O w.field w.after w.full w.read pair (.inl i) active noPort D readD
  refine ⟨Y,?_,fun F boundary nested => ?_⟩
  · rw [← swapped]
    exact readD
  have rootFixed : D (observedEdge O (.inr 0)) = w.full (observedEdge O (.inr 0)) := by
    rw [readD (.inl (.inr 0)),w.read (.inl (.inr 0))]
    exact congrFun wordFixed 0
  have atShared : D (observedEdge O (.inl i)) ≠ w.full (observedEdge O (.inl i)) := by
    rw [readD (.inl (.inl i)),w.read (.inl (.inl i))]
    change next.color (.inl i) ≠ w.field.color (.inl i)
    rw [show next.color (.inl i) = Color.swap pair.colors.1 pair.colors.2 (w.field.color (.inl i)) from
      switchRegion_color_of_mem _ w.field pair _ _ (Relation.EqvGen.refl _)]
    have ne : pair.colors.1 ≠ pair.colors.2 := by cases pair <;> decide +kernel
    rcases active with h | h
    · rw [h,Color.swap_eq_left]; exact ne.symm
    · rw [h,Color.swap_eq_right]; exact ne
  have inactive : ¬ pairActiveColor .redBlue (D (observedEdge O (.inl i))) := by
    have toggle := L0JointFaceExchange.cross_pair_toggle (source O) w.full pair cross Y
      (observedEdge O (.inl i))
    rw [← swapped,ite_eq_left ((changed _).mpr atShared)] at toggle
    have oldActive : pairActiveColor .redBlue (w.full (observedEdge O (.inl i))) :=
      w.full.mem_bicoloredSet_of_mem_kempeComponentSet shared
    exact fun newActive => (toggle.mp newActive) oldActive
  have unchanged : ∀ e, e ∉ FaceRegionDegree.edges (source O) w.faces → D e = w.full e := by
    intro e notInside
    by_contra differs
    let d := GoertzelV24RotationCycleSpace.chosenDart (source O) e
    have edge : (source O).edgeOf d = e :=
      GoertzelV24RotationCycleSpace.chosenDart_edgeOf (source O) e
    have cut := (boundary d).mp (edge.symm ▸ (changed e).mpr differs)
    apply notInside
    rw [← edge,FaceRegionDegree.edge_mem_iff]
    exact cut.elim (fun h => .inl (nested h.1)) (fun h => .inr (nested h.2))
  have lost : D (observedEdge O (.inl i)) ≠ red ∧ D (observedEdge O (.inl i)) ≠ blue := by
    exact not_or.mp inactive
  obtain ⟨L,rootIn,B,baseOutside,boundaryB,strict,card⟩ :=
    confined_recolouring_decreases (source O) injective sphere two w.full D taitD
      red blue rb_valid w.component w.faces w.outside w.boundary unchanged
      (observedEdge O (.inr 0)) w.rootIn rootFixed
      (composeDartEquiv (.inl (.inl i))) shared lost base w.baseOutside
  have shores := KempeFaceRegionConnectivity.both_sides_connected
    (PhysicalForkCodeFaces.cubic3_of _ sphere.spherical.cubic sphere.vertexRotationCyclic)
    two (RotationFaceDual.connected (source O) sphere) D red blue L B boundaryB
  have nonempty : B.Nonempty := by
    obtain ⟨f⟩ := shores.1.nonempty
    exact ⟨f.val,f.property⟩
  let smaller : Witness O initial base :=
    ⟨w.after,next,proper,reached,shape,D,taitD,readD,L,rootIn,B,baseOutside,
      nonempty,boundaryB,shores.1,shores.2⟩
  exact (Nat.not_le_of_gt card) (minimal smaller)

/-- The permanent class supplies a least-area marked witness and an
actual closed cross-pair exchange with a vertex off the entire marked
chain. Every facial side of that same exchange escapes the minimum.
Neither the minimum nor the off-chain meeting is an extra hypothesis. -/
theorem trapped_class_supplies_essential_escaping_exchange
    (injective : Function.Injective (source O).endpoints)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (two : OrbitFacesTwoSided (source O)) (proper : IsProper initial)
    (noncrossing : ∀ (c : Coloring (outside O)) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (L0AffectedClosedComponent.exteriorCubic O sphere) c hc pair))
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
  classical
  let cubic := L0AffectedClosedComponent.exteriorCubic O sphere
  obtain ⟨seed,smallest⟩ := trapped_class_supplies_minimum O initial base
    injective sphere two proper noncrossing trapped
  obtain ⟨c,afterC,minC⟩ : ∃ c : Witness O initial base, c.after = false ∧
      ∀ next : Witness O initial base, c.faces.card ≤ next.faces.card := by
    cases afterEq : seed.after
    · exact ⟨seed,afterEq,smallest⟩
    · obtain ⟨v,_,afterV,facesV⟩ := marked_partner O initial base sphere noncrossing trapped seed
      refine ⟨v,by simpa only [afterEq,Bool.not_true] using afterV,?_⟩
      intro next
      rw [facesV]
      exact smallest next
  have shapeC : word c.field = fieldWord false := afterC ▸ c.shape
  have avoidsC : ∀ last, History (outside O) c.field last → ¬ Ready (word last) :=
    fun last tail => trapped last (History.trans (outside O) c.reached tail)
  have matesC : ∀ pair, physicalMate (outside O) cubic c.field c.proper pair = fieldMate false pair := by
    intro pair
    exact physical_mate_forced (outside O) cubic c.field c.proper false shapeC pair
      (noncrossing c.field c.proper pair) avoidsC
  obtain ⟨dp,_,wordD,matesD⟩ := L0CanonicalExchangeLocks.source_exchange_locks
    (outside O) cubic c.field c.proper shapeC noncrossing avoidsC false
  obtain ⟨v,fieldV,_,facesV⟩ := marked_partner O initial base sphere noncrossing trapped c
  have minV : ∀ next : Witness O initial base, v.faces.card ≤ next.faces.card := by
    intro next
    rw [facesV]
    exact minC next
  obtain ⟨after,pair,junction,off,cross,closedAt,offReach,markedJ,offOutside⟩ :=
    L0EssentialClosedComponent.source_exchange_supplies_essential O injective sphere two
      c.field c.proper shapeC matesC dp wordD matesD
  have currentProper : IsProper (L0AffectedClosedComponent.exchangeField
      (outside O) cubic c.field c.proper after) := by
    cases after
    · exact c.proper
    · exact dp
  obtain ⟨root,active,based⟩ := PortTangleCircuitLocality.active_at_vertex (outside O) cubic
    _ currentProper pair junction
  have noPort := (PortTangleCircuitLocality.closedAt_iff_no_port (outside O) _ pair root active).mp
    (by simpa only [based] using closedAt)
  have marked : L0MarkedSwitchSupport.markedVertices (outside O) c.field ((outside O).vert root) :=
    based ▸ markedJ
  have offReachRoot : (circuit (outside O)
      (L0AffectedClosedComponent.exchangeField (outside O) cubic c.field c.proper after) pair).Reach
      ((outside O).vert root) off := based ▸ offReach
  obtain ⟨w,minW,rootActive,rootClosed,markedNow,offReachNow,offOutsideNow⟩ : ∃ w : Witness O initial base,
      (∀ next : Witness O initial base, w.faces.card ≤ next.faces.card) ∧
      pairActiveDart w.field pair root ∧
      (∀ p, ¬ KempeConnected (outside O) w.field pair root (.inr p)) ∧
      (PortTangleCircuitMultigraph.circuit (outside O) w.field .redBlue).Reach
        ((outside O).vert (.inr 0)) ((outside O).vert root) ∧
      (circuit (outside O) w.field pair).Reach ((outside O).vert root) off ∧
      ¬ L0MarkedSwitchSupport.markedVertices (outside O) w.field off := by
    cases after
    · exact ⟨c,minC,active,noPort,marked,offReachRoot,offOutside⟩
    · refine ⟨v,minV,?_,?_,?_,?_,?_⟩
      · simpa only [L0AffectedClosedComponent.exchangeField,ite_true,fieldV] using active
      · simpa only [L0AffectedClosedComponent.exchangeField,ite_true,fieldV] using noPort
      · rw [fieldV]
        exact (L0MarkedSwitchSupport.rb_reach_iff (outside O) cubic c.field c.proper _ _).mp marked
      · rw [fieldV]
        exact offReachRoot
      · rw [fieldV]
        exact fun inside => offOutside
          ((L0MarkedSwitchSupport.rb_reach_iff (outside O) cubic c.field c.proper _ _).mpr inside)
  have zero : pairActiveDart w.field .redBlue (.inr 0) := by
    change pairActiveColor .redBlue (word w.field 0)
    rw [w.shape]
    cases w.after
    · exact .inr rfl
    · exact .inl rfl
  obtain ⟨i,activeI,rbActiveI,markedI,closedI,sameVertex⟩ : ∃ i : I,
      pairActiveDart w.field pair (.inl i) ∧ pairActiveDart w.field .redBlue (.inl i) ∧
      KempeConnected (outside O) w.field .redBlue (.inr 0) (.inl i) ∧
      (∀ p, ¬ KempeConnected (outside O) w.field pair (.inl i) (.inr p)) ∧
      (outside O).vert (.inl i) = (outside O).vert root := by
    obtain ⟨dart,hv,activeDart,rbActiveDart⟩ := PortTangleCircuitLocality.exists_shared_dart
      (outside O) cubic w.field w.proper pair .redBlue ((outside O).vert root)
    have joined := kempeConnected_of_active_of_vert_eq (outside O) w.field pair
      rootActive activeDart hv.symm
    have boundaryFree (p) : ¬ KempeConnected (outside O) w.field pair dart (.inr p) :=
      fun path => rootClosed p (Relation.EqvGen.trans _ _ _ joined path)
    have inMarked : KempeConnected (outside O) w.field .redBlue (.inr 0) dart := by
      apply (PortTangleCircuitMultigraph.dart_reach_iff (outside O) w.field .redBlue zero rbActiveDart).mp
      rwa [hv]
    rcases dart with i | p
    · exact ⟨i,activeDart,rbActiveDart,inMarked,boundaryFree,hv⟩
    · exact (boundaryFree p (.refl _)).elim
  have shared : observedEdge O (.inl i) ∈ w.full.kempeComponentSet red blue w.component := by
    have lifted := L0ClosedCycleSourceLift.connected_maps_to_one_source_component
      O w.field w.after w.full w.read .redBlue (.inr 0) zero (.inl i) markedI
    exact ⟨lifted.1,lifted.2.trans w.rootIn.2⟩
  obtain ⟨Y,read,noNesting⟩ := minimum_rejects_nested_exchange O initial base injective sphere two
    w minW pair cross i activeI closedI shared
  have valid : ValidColorPair pair.colors.1 pair.colors.2 := by
    unfold ValidColorPair
    cases pair <;> decide +kernel
  obtain ⟨F,outsideF,nonemptyF,boundaryF,_,_⟩ :=
    KempeFaceRegionConnectivity.exists_component_region injective sphere two w.full w.tait valid Y base
  have evenCut := marked_exchange_boundary_even O initial base sphere.spherical.cubic w pair cross Y
  have notFive : ((source O).vertexSideEdgeBoundary
      (KempeJunctionCutParity.vertices (source O) w.full red blue w.component ∩
       KempeJunctionCutParity.vertices (source O) w.full pair.colors.1 pair.colors.2 Y)).card ≠ 5 := by
    obtain ⟨n,size⟩ := evenCut
    omega
  exact ⟨w,minW,pair,i,activeI,cross,closedI,shared,
    ⟨off,sameVertex ▸ offReachNow,offOutsideNow⟩,Y,read,F,nonemptyF,outsideF,
    boundaryF,noNesting F boundaryF,evenCut,notFive⟩

/-- Forgetting the off-chain vertex recovers the earlier escape theorem. -/
theorem trapped_class_supplies_escaping_exchange
    (injective : Function.Injective (source O).endpoints)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (two : OrbitFacesTwoSided (source O)) (proper : IsProper initial)
    (noncrossing : ∀ (c : Coloring (outside O)) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (L0AffectedClosedComponent.exteriorCubic O sphere) c hc pair))
    (trapped : ∀ last, History (outside O) initial last → ¬ L0RimCoclosure.Ready (word last)) :
    ∃ w : Witness O initial base,
      (∀ next : Witness O initial base, w.faces.card ≤ next.faces.card) ∧
      ∃ pair : TaitColorPair, ∃ i : I, ∃ active : pairActiveDart w.field pair (.inl i),
        pair ≠ .redBlue ∧
        (∀ p, ¬ KempeConnected (outside O) w.field pair (.inl i) (.inr p)) ∧
        observedEdge O (.inl i) ∈ w.full.kempeComponentSet red blue w.component ∧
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
  obtain ⟨w,minW,pair,i,active,cross,closed,shared,_,rest⟩ :=
    trapped_class_supplies_essential_escaping_exchange O initial base
      injective sphere two proper noncrossing trapped
  exact ⟨w,minW,pair,i,active,cross,closed,shared,rest⟩

end
end Mettapedia.GraphTheory.FourColor.L0MinimumMarkedRegion
