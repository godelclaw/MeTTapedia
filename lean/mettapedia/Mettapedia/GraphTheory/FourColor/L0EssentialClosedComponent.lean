import Mettapedia.GraphTheory.FourColor.L0AffectedClosedComponent
import Mettapedia.GraphTheory.FourColor.ClosedComponentRegionPartition

/-! # A forced closed exchange leaves the marked vertex support

Closed components wholly within a region transport with its colour-pair
relabeling. Closed components wholly outside transport without relabeling.
Consequently a discrepancy in the joint closed count requires a component
that crosses the vertex region. Applied to the canonical source exchange,
this supplies a closed cross-pair component with a genuine off-chain vertex.
-/

namespace Mettapedia.GraphTheory.FourColor.L0EssentialClosedComponent

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCutParity GoertzelV24PortTangleCommonKempeWeb
open GoertzelV24HexagonPairingTargetAwareBoundary GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open GoertzelV24BoundaryEssentialGluing GoertzelV24BoundaryEssentialGluing.Multigraph
open ComponentSupportTransport PortTangleCircuitLocality PortTangleCircuitMultigraph
open L0CanonicalExchangeLocks L0PhysicalCircuitCount L0HiddenCircuitParity L0MarkedSwitchSupport
open L0AffectedClosedComponent L0SewnCircuitCount
open PortTangleKempeHistory
open GoertzelV24OpenTangleComposition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def conjugate : TaitColorPair → TaitColorPair
  | .redBlue => .redBlue
  | .redPurple => .bluePurple
  | .bluePurple => .redPurple

private theorem active_conjugate (pair : TaitColorPair) (a : Color) :
    pairActiveColor (conjugate pair) (Color.swap red blue a) ↔ pairActiveColor pair a := by
  cases pair <;> unfold pairActiveColor Color.twoColor conjugate TaitColorPair.colors <;>
    revert a <;> decide +kernel

variable {V I P : Type} [Fintype V] [Fintype I] [Fintype P]
  [DecidableEq V] [DecidableEq I] [DecidableEq P] (T : PortTangle V I P)

omit [Fintype V] [Fintype I] [Fintype P] [DecidableEq V] [DecidableEq I] [DecidableEq P] in
private theorem steps_at (c d : Coloring T) (pair other : TaitColorPair) (v : V)
    (same : ∀ x, T.vert x = v → (pairActiveDart c pair x ↔ pairActiveDart d other x))
    (w : V) : (circuit T c pair).Step v w ↔ (circuit T d other).Step v w := by
  rw [step_iff,step_iff]
  change (∃ i, pairActiveDart c pair (.inl i) ∧ _) ↔
    (∃ i, pairActiveDart d other (.inl i) ∧ _)
  have activity (i : I)
      (ends : (T.vert (.inl i) = v ∧ T.vert (.inl (T.alpha i)) = w) ∨
        (T.vert (.inl i) = w ∧ T.vert (.inl (T.alpha i)) = v)) :
      pairActiveDart c pair (.inl i) ↔ pairActiveDart d other (.inl i) := by
    rcases ends with ⟨hv,_⟩ | ⟨_,hv⟩
    · exact same _ hv
    · rw [← pairActiveDart_alpha_iff T c pair i,← pairActiveDart_alpha_iff T d other i]
      exact same _ hv
  exact ⟨fun ⟨i,active,ends⟩ => ⟨i,(activity i ends).mp active,ends⟩,
    fun ⟨i,active,ends⟩ => ⟨i,(activity i ends).mpr active,ends⟩⟩

omit [Fintype V] [Fintype I] [Fintype P] [DecidableEq V] [DecidableEq I] [DecidableEq P] in
private theorem boundary_at (c d : Coloring T) (pair other : TaitColorPair) (v : V)
    (same : ∀ x, T.vert x = v → (pairActiveDart c pair x ↔ pairActiveDart d other x)) :
    BoundaryAt T c pair v ↔ BoundaryAt T d other v := by
  exact ⟨fun ⟨p,active,hv⟩ => ⟨p,(same _ hv).mp active,hv⟩,
    fun ⟨p,active,hv⟩ => ⟨p,(same _ hv).mpr active,hv⟩⟩

def insideCount (c : Coloring T) (pair : TaitColorPair) (S : V → Prop) : Nat :=
  Nat.card (ClosedComponents (circuit T c pair) (fun v => BoundaryAt T c pair v ∨ ¬ S v))

def outsideCount (c : Coloring T) (pair : TaitColorPair) (S : V → Prop) : Nat :=
  Nat.card (ClosedComponents (circuit T c pair) (fun v => BoundaryAt T c pair v ∨ S v))

omit [Fintype V] [Fintype I] [Fintype P] [DecidableEq V] [DecidableEq I] [DecidableEq P] in
/-- Components wholly inside the changed stars are transported with the
same palette relabeling; their lengths and number are unrestricted. -/
theorem inside_count_eq (c d : Coloring T) (S : V → Prop)
    (changed : ∀ x, S (T.vert x) → d.color x = Color.swap red blue (c.color x))
    (pair : TaitColorPair) : insideCount T c pair S = insideCount T d (conjugate pair) S := by
  have activity (v : V) (inside : S v) (x : I ⊕ P) (hx : T.vert x = v) :
      pairActiveDart c pair x ↔ pairActiveDart d (conjugate pair) x := by
    change pairActiveColor pair (c.color x) ↔ pairActiveColor (conjugate pair) (d.color x)
    rw [changed x (hx ▸ inside)]
    exact (active_conjugate pair _).symm
  apply ComponentSupportTransport.closed_count_eq _ _ _ _ (fun v => ¬ S v)
  · intro v hv w
    exact steps_at T c d pair (conjugate pair) v (activity v (not_not.mp hv)) w
  · intro v hv
    exact or_congr (boundary_at T c d pair (conjugate pair) v (activity v (not_not.mp hv))) Iff.rfl
  · intro v closed w reached outside
    exact closed w reached (.inr outside)
  · intro v closed w reached outside
    exact closed w reached (.inr outside)

omit [Fintype V] [Fintype I] [Fintype P] [DecidableEq V] [DecidableEq I] [DecidableEq P] in
/-- Components wholly outside the changed stars retain their original
colour pair and their complete vertex support. -/
theorem outside_count_eq (c d : Coloring T) (S : V → Prop)
    (unchanged : ∀ x, ¬ S (T.vert x) → d.color x = c.color x)
    (pair : TaitColorPair) : outsideCount T c pair S = outsideCount T d pair S := by
  apply ComponentSupportTransport.closed_count_eq _ _ _ _ S
  · exact local_steps T c d S unchanged pair
  · intro v hv
    exact or_congr (local_boundary T c d S unchanged pair v hv) Iff.rfl
  · intro v closed w reached inside
    exact closed w reached (.inr inside)
  · intro v closed w reached inside
    exact closed w reached (.inr inside)

omit [Fintype I] [Fintype P] [DecidableEq V] [DecidableEq I] [DecidableEq P] in
theorem closed_count_partition (c : Coloring T) (S : V → Prop) (pair : TaitColorPair)
    (pure : ∀ v, ClosedAt (circuit T c pair) (BoundaryAt T c pair) v →
      ∀ w, (circuit T c pair).Reach v w → (S v ↔ S w)) :
    closedCount T c pair = insideCount T c pair S + outsideCount T c pair S :=
  ClosedComponentRegionPartition.card_partition _ _ S pure

section Six
variable (E : PortTangle V I (Fin 6))

theorem marked_star_inside (cubic : GoertzelV24PortTangleCutParity.IsCubic E)
    (c : Coloring E) (proper : IsProper c)
    (zero : pairActiveDart c .redBlue (.inr 0)) (x : I ⊕ Fin 6)
    (inside : markedVertices E c (E.vert x)) :
    (sourceSwitch E cubic c proper false).color x = Color.swap red blue (c.color x) := by
  classical
  change (if selectedPhysicalComponents E c .redBlue
      {0,physicalMate E cubic c proper .redBlue 0} x then Color.swap red blue (c.color x)
      else c.color x) = Color.swap red blue (c.color x)
  by_cases selected : selectedPhysicalComponents E c .redBlue
      {0,physicalMate E cubic c proper .redBlue 0} x
  · exact ite_eq_left selected
  · have inactive : ¬ pairActiveDart c .redBlue x := by
      intro active
      exact selected ⟨0,by simp,zero,(dart_reach_iff E c .redBlue zero active).mp inside⟩
    rw [ite_eq_right selected]
    exact (Color.swap_ne red blue _ (fun h => inactive (.inl h))
      (fun h => inactive (.inr h))).symm

variable (O : OpenTangleData V I (Fin 6))

/-- The closed component forced by canonical parity can be chosen to
contain both a marked-chain vertex and a vertex off that entire chain.
Components supported wholly on the chain cancel across conjugate pairs. -/
theorem source_exchange_supplies_essential
    (injective : Function.Injective (source O).endpoints)
    (sphere : BridgelessSphericalCubicMapData (source O))
    (two : OrbitFacesTwoSided (source O))
    (c : Coloring (outside O)) (cp : IsProper c)
    (wordC : word c = fieldWord false)
    (matesC : ∀ pair, physicalMate (outside O) (exteriorCubic O sphere) c cp pair = fieldMate false pair)
    (dp : IsProper (sourceSwitch (outside O) (exteriorCubic O sphere) c cp false))
    (wordD : word (sourceSwitch (outside O) (exteriorCubic O sphere) c cp false) = fieldWord true)
    (matesD : ∀ pair, physicalMate (outside O) (exteriorCubic O sphere)
      (sourceSwitch (outside O) (exteriorCubic O sphere) c cp false) dp pair = fieldMate true pair) :
    ∃ after : Bool, ∃ pair : TaitColorPair, ∃ v w : V,
      pair ≠ .redBlue ∧
      ClosedAt (circuit (outside O) (exchangeField (outside O) (exteriorCubic O sphere) c cp after) pair)
        (BoundaryAt (outside O) (exchangeField (outside O) (exteriorCubic O sphere) c cp after) pair) v ∧
      (circuit (outside O) (exchangeField (outside O) (exteriorCubic O sphere) c cp after) pair).Reach v w ∧
      markedVertices (outside O) c v ∧ ¬ markedVertices (outside O) c w := by
  classical
  let T := outside O
  let cubic := exteriorCubic O sphere
  let d := sourceSwitch T cubic c cp false
  let S := markedVertices T c
  have zero : pairActiveDart c .redBlue (.inr 0) := by
    change pairActiveColor .redBlue (word c 0)
    rw [wordC]
    exact .inr rfl
  have zeroD : pairActiveDart d .redBlue (.inr 0) := (rb_activity T cubic c cp _).mp zero
  by_contra none
  have pure (after : Bool) (pair : TaitColorPair) (v : V)
      (closed : ClosedAt (circuit T (exchangeField T cubic c cp after) pair)
        (BoundaryAt T (exchangeField T cubic c cp after) pair) v)
      (w : V) (path : (circuit T (exchangeField T cubic c cp after) pair).Reach v w) : S v ↔ S w := by
    have avoidRB : pair = .redBlue → ¬ S v := by
      rintro rfl inside
      have reached : (circuit T (exchangeField T cubic c cp after) .redBlue).Reach v (T.vert (.inr 0)) := by
        cases after
        · exact GoertzelV24BoundaryEssentialGluing.Multigraph.reach_symm inside
        · exact (rb_reach_iff T cubic c cp _ _).mp
            (GoertzelV24BoundaryEssentialGluing.Multigraph.reach_symm inside)
      exact closed _ reached ⟨0,by cases after <;> assumption,rfl⟩
    constructor
    · intro inside
      by_contra outside
      exact none ⟨after,pair,v,w,fun eq => avoidRB eq inside,closed,path,inside,outside⟩
    · intro inside
      by_contra outside
      have closedW : ClosedAt (circuit T (exchangeField T cubic c cp after) pair)
          (BoundaryAt T (exchangeField T cubic c cp after) pair) w :=
        fun u tail => closed u (path.trans tail)
      have reverse := GoertzelV24BoundaryEssentialGluing.Multigraph.reach_symm path
      have notRB : pair ≠ .redBlue := by
        intro eq
        subst pair
        have reached : (circuit T (exchangeField T cubic c cp after) .redBlue).Reach w (T.vert (.inr 0)) := by
          cases after
          · exact GoertzelV24BoundaryEssentialGluing.Multigraph.reach_symm inside
          · exact (rb_reach_iff T cubic c cp _ _).mp
              (GoertzelV24BoundaryEssentialGluing.Multigraph.reach_symm inside)
        exact closedW _ reached ⟨0,by cases after <;> assumption,rfl⟩
      exact none ⟨after,pair,w,v,notRB,closedW,reverse,inside,outside⟩
  have before (pair : TaitColorPair) := closed_count_partition T c S pair (pure false pair)
  have after (pair : TaitColorPair) := closed_count_partition T d S pair (pure true pair)
  have ins (pair : TaitColorPair) := inside_count_eq T c d S
    (marked_star_inside T cubic c cp zero) pair
  have outs (pair : TaitColorPair) := outside_count_eq T c d S
    (unchanged_outside T cubic c cp zero) pair
  have bc0 := L0BoundaryFreeComponentCount.count_with_closed T c false cubic cp wordC matesC 0
  have bc1 := L0BoundaryFreeComponentCount.count_with_closed T c false cubic cp wordC matesC 1
  have bc2 := L0BoundaryFreeComponentCount.count_with_closed T c false cubic cp wordC matesC 2
  have ad0 := L0BoundaryFreeComponentCount.count_with_closed T d true cubic dp wordD matesD 0
  have ad1 := L0BoundaryFreeComponentCount.count_with_closed T d true cubic dp wordD matesD 1
  have ad2 := L0BoundaryFreeComponentCount.count_with_closed T d true cubic dp wordD matesD 2
  have before0 := before .redBlue
  have before1 := before .redPurple
  have before2 := before .bluePurple
  have after0 := after .redBlue
  have after1 := after .redPurple
  have after2 := after .bluePurple
  have ins0 := ins .redBlue
  have ins1 := ins .redPurple
  have ins2 := ins .bluePurple
  have outs0 := outs .redBlue
  have outs1 := outs .redPurple
  have outs2 := outs .bluePurple
  simp only [conjugate] at ins0 ins1 ins2
  change closedCount T c .redBlue + 2 = exteriorCount T c .redBlue at bc0
  change closedCount T c .redPurple + 2 = exteriorCount T c .redPurple at bc1
  change closedCount T c .bluePurple + 2 = exteriorCount T c .bluePurple at bc2
  change closedCount T d .redBlue + 2 = exteriorCount T d .redBlue at ad0
  change closedCount T d .redPurple + 2 = exteriorCount T d .redPurple at ad1
  change closedCount T d .bluePurple + 2 = exteriorCount T d .bluePurple at ad2
  have total : exteriorTotal T d = exteriorTotal T c := by
    unfold exteriorTotal
    omega
  exact exterior_parity_changes O injective sphere two c d cp dp wordC wordD matesC matesD
    (L0ClosedComponentSupply.source_switch_pointwise O cubic c cp) (congrArg (fun n => n % 2) total)

end Six
end
end Mettapedia.GraphTheory.FourColor.L0EssentialClosedComponent
