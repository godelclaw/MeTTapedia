import Mettapedia.GraphTheory.FourColor.L0MinimumMarkedRegion

/-! # Closed exchanges connect the two boundary-bearing red/blue paths

In a permanently avoiding canonical class, arbitrary red/blue phases retain
their forced boundary readings. Parity prevents a saturated vertex cut from
separating the two boundary-bearing red/blue paths without a closed cross-pair
component crossing that cut in one of these actual phases.

The resulting incidence connection is not a colouring history that finishes
the rim. Each cross-pair connection retains its complete phase field; no
components from different fields are identified or switched together.
-/

namespace Mettapedia.GraphTheory.FourColor.L0ClosedPhaseExchangeCuts

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24OpenTangleComposition GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceOrbitIncidence
open GoertzelV24PhysicalKempeNoncrossingClosure GoertzelV24BoundaryEssentialGluing.Multigraph
open L0CanonicalExchangeLocks L0PhysicalCircuitCount L0EssentialClosedComponent
open L0SewnCircuitCount (source outside)
open PortTangleCircuitMultigraph PortTangleCircuitLocality ComponentSupportTransport PortTangleKempeHistory

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (T : PortTangle V I (Fin 6))

/-- A phase is one actual union of current red/blue components, with its
literal canonical boundary. It retains the selected darts and full field. -/
structure CanonicalPhase (c : Coloring T) where
  selected : I ⊕ Fin 6 → Prop
  decidable : DecidablePred selected
  region : KempeRegion T c .redBlue selected
  after : Bool
  shape : word (@switchRegion _ _ _ T c .redBlue selected decidable region) = fieldWord after

def CanonicalPhase.field {c : Coloring T} (phase : CanonicalPhase T c) : Coloring T :=
  @switchRegion _ _ _ T c .redBlue phase.selected phase.decidable phase.region

theorem CanonicalPhase.history {c : Coloring T} (phase : CanonicalPhase T c) :
    History T c phase.field :=
  @History.step _ _ _ T c c (.nil c) .redBlue phase.selected phase.decidable phase.region

theorem CanonicalPhase.proper {c : Coloring T} (proper : IsProper c)
    (phase : CanonicalPhase T c) : IsProper phase.field :=
  History.isProper T phase.history proper

/-- Every phase retains the whole red/blue geometry, including components
disjoint from the ports. -/
theorem CanonicalPhase.rb_activity {c : Coloring T} (phase : CanonicalPhase T c)
    (x : I ⊕ Fin 6) : pairActiveDart phase.field .redBlue x ↔ pairActiveDart c .redBlue x :=
  @pairActiveDart_switchRegion_iff _ _ _ T c .redBlue phase.selected phase.decidable phase.region x

theorem CanonicalPhase.partialSwap {c : Coloring T} (phase : CanonicalPhase T c)
    (x : I ⊕ Fin 6) : phase.field.color x = c.color x ∨
      phase.field.color x = Equiv.swap red blue (c.color x) := by
  by_cases selected : phase.selected x
  · have changed := @switchRegion_color_of_mem _ _ _ T c .redBlue phase.selected
      phase.decidable phase.region x selected
    have same : ∀ a : Color, Color.swap red blue a = Equiv.swap red blue a := by decide +kernel
    exact .inr (changed.trans (same _))
  · exact .inl (@switchRegion_color_of_not_mem _ _ _ T c .redBlue phase.selected
      phase.decidable phase.region x selected)

private def cutSelected (c : Coloring T) (S : V → Prop) (x : I ⊕ Fin 6) : Prop :=
  S (T.vert x) ∧ pairActiveDart c .redBlue x

private theorem cutRegion (c : Coloring T) (S : V → Prop)
    (saturated : ∀ v w, (circuit T c .redBlue).Reach v w → (S v ↔ S w)) :
    KempeRegion T c .redBlue (cutSelected T c S) where
  active _ h := h.2
  alpha_closed i := by
    by_cases active : pairActiveDart c .redBlue (.inl i)
    · have step : (circuit T c .redBlue).Step (T.vert (.inl i)) (T.vert (.inl (T.alpha i))) :=
        (step_iff T c .redBlue _ _).mpr ⟨i,active,.inl ⟨rfl,rfl⟩⟩
      exact and_congr (saturated _ _ (.single step)).symm (pairActiveDart_alpha_iff T c .redBlue i)
    · have other : ¬ pairActiveDart c .redBlue (.inl (T.alpha i)) :=
        fun h => active ((pairActiveDart_alpha_iff T c .redBlue i).mp h)
      simp only [cutSelected,active,other,and_false]
  vertex_closed x y _ _ same := by
    unfold cutSelected
    rw [same]
    simp_all

private def cutField (c : Coloring T) (S : V → Prop)
    (saturated : ∀ v w, (circuit T c .redBlue).Reach v w → (S v ↔ S w)) : Coloring T := by
  classical
  exact switchRegion T c .redBlue (cutSelected T c S) (cutRegion T c S saturated)

private theorem cutField_color (c : Coloring T) (S : V → Prop)
    (saturated : ∀ v w, (circuit T c .redBlue).Reach v w → (S v ↔ S w))
    (x : I ⊕ Fin 6) :
    (cutField T c S saturated).color x =
      if S (T.vert x) then Color.swap red blue (c.color x) else c.color x := by
  classical
  dsimp only [cutField,switchRegion]
  by_cases hs : S (T.vert x)
  · by_cases active : pairActiveDart c .redBlue x
    · simp only [cutSelected,hs,active,and_self,ite_true,TaitColorPair.colors]
    · simp only [cutSelected,hs,active,and_false,ite_false,ite_true]
      exact (Color.swap_ne red blue _ (fun h => active (.inl h))
        (fun h => active (.inr h))).symm
  · simp only [cutSelected,hs,false_and,ite_false]

private theorem cutField_word (c : Coloring T) (shape : word c = fieldWord false)
    (S : V → Prop)
    (saturated : ∀ v w, (circuit T c .redBlue).Reach v w → (S v ↔ S w))
    (zero : S (T.vert (.inr 0))) (five : S (T.vert (.inr 5)))
    (three : ¬ S (T.vert (.inr 3))) (four : ¬ S (T.vert (.inr 4))) :
    word (cutField T c S saturated) = fieldWord true := by
  funext p
  change (cutField T c S saturated).color (.inr p) = fieldWord true p
  rw [cutField_color]
  have port : c.color (.inr p) = fieldWord false p := congrFun shape p
  rw [port]
  fin_cases p <;>
    simp [zero,five,three,four,fieldWord,L0CanonicalExchangeLocks.exchangeWord,
      L0CanonicalObstruction.exteriorWord,Color.swap,red,blue,purple]

/-- The cut phase has the prescribed word and is a genuine component-union
phase. Its size and number of closed selected components are unrestricted. -/
def cutPhase (c : Coloring T) (shape : word c = fieldWord false)
    (S : V → Prop)
    (saturated : ∀ v w, (circuit T c .redBlue).Reach v w → (S v ↔ S w))
    (zero : S (T.vert (.inr 0))) (five : S (T.vert (.inr 5)))
    (three : ¬ S (T.vert (.inr 3))) (four : ¬ S (T.vert (.inr 4))) : CanonicalPhase T c := by
  classical
  exact ⟨cutSelected T c S,inferInstance,cutRegion T c S saturated,true,
    cutField_word T c shape S saturated zero five three four⟩

/-- A connection records either the unchanged red/blue geometry or a closed
cross-pair component in one complete canonical red/blue phase of the seed. -/
def ContactStep (c : Coloring T) (v w : V) : Prop :=
  (circuit T c .redBlue).Reach v w ∨
    ∃ phase : CanonicalPhase T c, ∃ pair : TaitColorPair,
      pair ≠ .redBlue ∧
      ClosedAt (circuit T phase.field pair) (BoundaryAt T phase.field pair) v ∧
      (circuit T phase.field pair).Reach v w

/-- An incidence connection; it is deliberately distinct from a Kempe history. -/
def ContactReach (c : Coloring T) : V → V → Prop := Relation.EqvGen (ContactStep T c)

private def initialPhase (c : Coloring T) (shape : word c = fieldWord false) : CanonicalPhase T c where
  selected _ := False
  decidable _ := isFalse id
  region := ⟨fun _ h => h.elim,fun _ => Iff.rfl,fun _ _ _ _ _ => Iff.rfl⟩
  after := false
  shape := by
    funext p
    change (if False then Color.swap red blue (c.color (.inr p)) else c.color (.inr p)) = fieldWord false p
    exact congrFun shape p

private theorem initialPhase_field (c : Coloring T) (shape : word c = fieldWord false) :
    (initialPhase T c shape).field = c := by
  apply Coloring.ext'
  funext x
  rfl

variable (O : OpenTangleData V I (Fin 6))

/-- Every saturated cut separating the two boundary-bearing paths is crossed
by an actual closed cross-pair component in a canonical phase of the same seed.
Permanent avoidance supplies both complete boundary packets. -/
theorem phase_cut_supplies_crossing
    (injective : Function.Injective (source O).endpoints)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (two : OrbitFacesTwoSided (source O))
    (c : Coloring (outside O)) (cp : IsProper c) (shape : word c = fieldWord false)
    (noncrossing : ∀ (f : Coloring (outside O)) (proper : IsProper f) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (L0AffectedClosedComponent.exteriorCubic O sphere) f proper pair))
    (trapped : ∀ last, History (outside O) c last → ¬ L0RimCoclosure.Ready (word last))
    (S : V → Prop)
    (saturated : ∀ v w, (circuit (outside O) c .redBlue).Reach v w → (S v ↔ S w))
    (zero : S ((outside O).vert (.inr 0))) (five : S ((outside O).vert (.inr 5)))
    (three : ¬ S ((outside O).vert (.inr 3))) (four : ¬ S ((outside O).vert (.inr 4))) :
    ∃ phase : CanonicalPhase (outside O) c, ∃ pair : TaitColorPair, ∃ v w : V,
      pair ≠ .redBlue ∧
      ClosedAt (circuit (outside O) phase.field pair) (BoundaryAt (outside O) phase.field pair) v ∧
      (circuit (outside O) phase.field pair).Reach v w ∧ S v ∧ ¬ S w := by
  let E := outside O
  let cubic := L0AffectedClosedComponent.exteriorCubic O sphere
  let phase := cutPhase E c shape S saturated zero five three four
  let d := phase.field
  have dp : IsProper d := phase.proper E cp
  have wordD : word d = fieldWord true := phase.shape
  have matesC : ∀ pair, physicalMate E cubic c cp pair = fieldMate false pair := by
    intro pair
    exact L0CanonicalObstruction.physical_mate_forced E cubic c cp false shape pair
      (noncrossing c cp pair) trapped
  have avoidsD : ∀ last, History E d last → ¬ L0RimCoclosure.Ready (word last) :=
    fun last tail => trapped last (History.trans E (phase.history E) tail)
  have matesD : ∀ pair, physicalMate E cubic d dp pair = fieldMate true pair := by
    intro pair
    exact exchange_mate_forced E cubic d dp false wordD pair (noncrossing d dp pair) avoidsD
  have changed (x) (inside : S (E.vert x)) : d.color x = Color.swap red blue (c.color x) := by
    change (cutField E c S saturated).color x = _
    rw [cutField_color,ite_eq_left inside]
  have unchanged (x) (outsideS : ¬ S (E.vert x)) : d.color x = c.color x := by
    change (cutField E c S saturated).color x = _
    rw [cutField_color,ite_eq_right outsideS]
  obtain ⟨after,pair,v,w,cross,closed,path,inside,outsideS⟩ :=
    star_swap_supplies_crossing O injective sphere two c d cp dp shape wordD matesC matesD
      S saturated changed unchanged
  cases after
  · refine ⟨initialPhase E c shape,pair,v,w,cross,?_,?_,inside,outsideS⟩
    · rwa [initialPhase_field]
    · rwa [initialPhase_field]
  · exact ⟨phase,pair,v,w,cross,closed,path,inside,outsideS⟩

/-- Closed cross-pair components across canonical red/blue phases connect
the two boundary-bearing red/blue paths in their joint incidence relation.
This is not a claim that one component meets both paths in one field. -/
theorem boundary_paths_contact_connected
    (injective : Function.Injective (source O).endpoints)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (two : OrbitFacesTwoSided (source O))
    (c : Coloring (outside O)) (cp : IsProper c) (shape : word c = fieldWord false)
    (noncrossing : ∀ (f : Coloring (outside O)) (proper : IsProper f) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (L0AffectedClosedComponent.exteriorCubic O sphere) f proper pair))
    (trapped : ∀ last, History (outside O) c last → ¬ L0RimCoclosure.Ready (word last)) :
    ContactReach (outside O) c ((outside O).vert (.inr 0)) ((outside O).vert (.inr 3)) := by
  let E := outside O
  let cubic := L0AffectedClosedComponent.exteriorCubic O sphere
  have mate : physicalMate E cubic c cp .redBlue = fieldMate false .redBlue :=
    L0CanonicalObstruction.physical_mate_forced E cubic c cp false shape .redBlue
      (noncrossing c cp .redBlue) trapped
  have a0 : pairActiveDart c .redBlue (.inr 0) := by
    change pairActiveColor .redBlue (word c 0)
    rw [shape]
    exact .inr rfl
  have a3 : pairActiveDart c .redBlue (.inr 3) := by
    change pairActiveColor .redBlue (word c 3)
    rw [shape]
    exact .inr rfl
  have a4 : pairActiveDart c .redBlue (.inr 4) := by
    change pairActiveColor .redBlue (word c 4)
    rw [shape]
    exact .inl rfl
  have a5 : pairActiveDart c .redBlue (.inr 5) := by
    change pairActiveColor .redBlue (word c 5)
    rw [shape]
    exact .inl rfl
  have linked05 : (circuit E c .redBlue).Reach (E.vert (.inr 0)) (E.vert (.inr 5)) :=
    (port_reach_iff E c .redBlue cubic cp 0 5 a0 a5).mpr (.inr (by rw [mate]; rfl))
  have linked34 : (circuit E c .redBlue).Reach (E.vert (.inr 3)) (E.vert (.inr 4)) :=
    (port_reach_iff E c .redBlue cubic cp 3 4 a3 a4).mpr (.inr (by rw [mate]; rfl))
  by_contra none
  let S : V → Prop := fun v => ContactReach E c (E.vert (.inr 0)) v
  have saturated (v w : V) (path : (circuit E c .redBlue).Reach v w) : S v ↔ S w := by
    have contact : ContactReach E c v w := .rel _ _ (.inl path)
    exact ⟨fun h => .trans _ _ _ h contact,fun h => .trans _ _ _ h (.symm _ _ contact)⟩
  have s0 : S (E.vert (.inr 0)) := .refl _
  have s5 : S (E.vert (.inr 5)) := .rel _ _ (.inl linked05)
  have not3 : ¬ S (E.vert (.inr 3)) := none
  have not4 : ¬ S (E.vert (.inr 4)) :=
    fun h => not3 ((saturated _ _ linked34).mpr h)
  obtain ⟨phase,pair,v,w,cross,closed,path,inside,outsideS⟩ :=
    phase_cut_supplies_crossing O injective sphere two c cp shape noncrossing trapped
      S saturated s0 s5 not3 not4
  exact outsideS (Relation.EqvGen.trans _ _ _ inside
    (Relation.EqvGen.rel _ _ (.inr ⟨phase,pair,cross,closed,path⟩)))

open L0MinimumMarkedRegion

/-- A phase of a reached canonical witness reconstructs a complete source
colouring with exactly the same marked component and connected facial shores. -/
theorem phase_witness (initial : Coloring (outside O)) (base : OrbitFace (source O))
    (w : Witness O initial base) (phase : CanonicalPhase (outside O) w.field) :
    ∃ next : Witness O initial base,
      next.field = phase.field ∧ next.after = phase.after ∧ next.faces = w.faces := by
  let E := outside O
  have proper := phase.proper E w.proper
  have reached := History.trans E w.reached (phase.history E)
  obtain ⟨D,tait,read⟩ := L0ClosedComponentSupply.complete O phase.field proper phase.after phase.shape
  have pathPart : ∀ a b : Bool, ∀ x : FullereneL0ColourContract.OldD,
      (FullereneL0ColourContract.oldField (fieldWord b) L0SewnCircuitCount.pathColors).color x =
        (FullereneL0ColourContract.oldField (fieldWord a) L0SewnCircuitCount.pathColors).color x ∨
      (FullereneL0ColourContract.oldField (fieldWord b) L0SewnCircuitCount.pathColors).color x =
        Equiv.swap red blue
          ((FullereneL0ColourContract.oldField (fieldWord a) L0SewnCircuitCount.pathColors).color x) := by
    decide +kernel
  have sourcePartial : ∀ e, D e = w.full e ∨ D e = Equiv.swap red blue (w.full e) :=
    RotationPartialSwapParity.partialSwap_of_readings _
      (L0ClosedComponentSupply.source_edge_surjective O) w.full D _ _ red blue w.read read
      (RotationPartialSwapParity.sum_partialSwap _ _ _ _ red blue
        (phase.partialSwap E) (pathPart w.after phase.after))
  exact transport_same_pair O initial base w phase.field proper reached phase.after
    phase.shape D tait read sourcePartial

/-- The incidence connection and every complete phase are supplied at one
and the same minimum over the entire actual reachable class. No favourable
contact, phase, input colouring or bounded repair schedule is assumed. -/
theorem trapped_class_supplies_minimum_contacts
    (injective : Function.Injective (source O).endpoints)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (two : OrbitFacesTwoSided (source O))
    (initial : Coloring (outside O)) (proper : IsProper initial)
    (base : OrbitFace (source O))
    (noncrossing : ∀ (f : Coloring (outside O)) (fp : IsProper f) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (L0AffectedClosedComponent.exteriorCubic O sphere) f fp pair))
    (trapped : ∀ last, History (outside O) initial last → ¬ L0RimCoclosure.Ready (word last)) :
    ∃ w : Witness O initial base,
      w.after = false ∧
      (∀ next : Witness O initial base, w.faces.card ≤ next.faces.card) ∧
      ContactReach (outside O) w.field ((outside O).vert (.inr 0)) ((outside O).vert (.inr 3)) ∧
      ∀ phase : CanonicalPhase (outside O) w.field,
        ∃ next : Witness O initial base,
          next.field = phase.field ∧ next.faces = w.faces ∧
          ∀ other : Witness O initial base, next.faces.card ≤ other.faces.card := by
  obtain ⟨seed,smallest⟩ := trapped_class_supplies_minimum O initial base
    injective sphere two proper noncrossing trapped
  obtain ⟨w,after,minimal⟩ : ∃ w : Witness O initial base,
      w.after = false ∧ ∀ next : Witness O initial base, w.faces.card ≤ next.faces.card := by
    cases shape : seed.after
    · exact ⟨seed,shape,smallest⟩
    · obtain ⟨w,_,after,faces⟩ := marked_partner O initial base sphere noncrossing trapped seed
      refine ⟨w,by simpa only [shape,Bool.not_true] using after,?_⟩
      intro next
      rw [faces]
      exact smallest next
  have shape : word w.field = fieldWord false := after ▸ w.shape
  have avoids : ∀ last, History (outside O) w.field last → ¬ L0RimCoclosure.Ready (word last) :=
    fun last tail => trapped last (History.trans (outside O) w.reached tail)
  refine ⟨w,after,minimal,boundary_paths_contact_connected O injective sphere two
    w.field w.proper shape noncrossing avoids,?_⟩
  intro phase
  obtain ⟨next,field,_,faces⟩ := phase_witness O initial base w phase
  refine ⟨next,field,faces,?_⟩
  intro other
  rw [faces]
  exact minimal other

end
end Mettapedia.GraphTheory.FourColor.L0ClosedPhaseExchangeCuts
