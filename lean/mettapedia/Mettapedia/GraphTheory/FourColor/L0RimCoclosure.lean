import Mettapedia.GraphTheory.FourColor.FullereneL0ColourContract
import Mettapedia.GraphTheory.FourColor.GoertzelV24PhysicalKempeNoncrossingClosure
import Mettapedia.GraphTheory.FourColor.PortTangleKempeHistory

/-! # Physical repair of two additional six-port rim patterns

The rim extension relation admits two further colour-pattern families after
one phase. The matching comes from the current physical components; the
five noncrossing six-port matchings suffice. Explicit internal colours
reconstruct the literal eight-cycle and its chord.

This is the standard boundary Kempe co-closure argument specialized to the
L₀ rim. Neither additional pattern extends through the old path, so the law
supplies a finishing step and does not supply general L₀ selection.
-/

namespace Mettapedia.GraphTheory.FourColor.L0RimCoclosure

open Color FullereneL0ColourContract
open GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCutParity GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24PhysicalKempeNoncrossingClosure PortTangleKempeHistory

def fullMate (pattern : Fin 5) : Fin 6 → Fin 6 :=
  ![![1,0,3,2,5,4], ![1,0,5,4,3,2], ![3,2,1,0,5,4],
    ![5,2,1,4,3,0], ![5,4,3,2,1,0]] pattern

def FullMatching (mate : Fin 6 → Fin 6) : Prop :=
  Function.Involutive mate ∧ (∀ p, mate p ≠ p) ∧ IsNoncrossingMatching mate

private instance (mate : Fin 6 → Fin 6) : Decidable (FullMatching mate) := by
  unfold FullMatching Function.Involutive IsNoncrossingMatching ChordsCross
  infer_instance

private theorem permutation_matching :
    ∀ mate : Equiv.Perm (Fin 6), FullMatching mate →
      ∃ pattern : Fin 5, ∀ p, mate p = fullMate pattern p := by
  decide +kernel

theorem full_matching_exhaustive (mate : Fin 6 → Fin 6) (h : FullMatching mate) :
    ∃ pattern : Fin 5, mate = fullMate pattern := by
  let perm : Equiv.Perm (Fin 6) := ⟨mate,mate,h.1,h.1⟩
  obtain ⟨pattern, same⟩ := permutation_matching perm h
  exact ⟨pattern,funext same⟩

def firstColour (pair : TaitColorPair) (reversed : Bool) : Color :=
  if reversed then pair.colors.2 else pair.colors.1

def secondColour (pair : TaitColorPair) (reversed : Bool) : Color :=
  if reversed then pair.colors.1 else pair.colors.2

def patternWord (pair : TaitColorPair) (reversed kind : Bool) : Word :=
  let a := firstColour pair reversed
  let b := secondColour pair reversed
  if kind then ![a,b,b,b,a,b] else ![a,b,a,b,a,a]

def selectedPorts (kind : Bool) (pattern : Fin 5) : Finset (Fin 6) :=
  if kind then ![{0,1},{0,1},{0,1,2,3},{0,5},{0,5}] pattern
  else ![{0,1},{0,1},{1,2},{1,2},{2,3}] pattern

def rawSwap (w : Word) (pair : TaitColorPair) (selected : Finset (Fin 6)) : Word :=
  fun p => if p ∈ selected then Color.swap pair.colors.1 pair.colors.2 (w p) else w p

def completion (pair : TaitColorPair) (reversed kind : Bool) (pattern : Fin 5) :
    Fin 9 → Color :=
  let a := firstColour pair reversed
  let b := secondColour pair reversed
  if kind then
    ![![a+b,b,a+b,a,a+b,b,a+b,a,a],
      ![a+b,b,a+b,a,a+b,b,a+b,a,a],
      ![a+b,b,a+b,b,a+b,b,a+b,a,a],
      ![a,a+b,a,a+b,a,a+b,b,a+b,b],
      ![a,a+b,a,a+b,a,a+b,b,a+b,b]] pattern
  else
    ![![a,a+b,b,a+b,a,a+b,b,a+b,b],
      ![a,a+b,b,a+b,a,a+b,b,a+b,b],
      ![a+b,b,a+b,a,a+b,b,a+b,b,a],
      ![a+b,b,a+b,a,a+b,b,a+b,b,a],
      ![b,a+b,a,a+b,b,a+b,b,a+b,a]] pattern

theorem pattern_active : ∀ (pair : TaitColorPair) (reversed kind : Bool) (p : Fin 6),
    patternWord pair reversed kind p = pair.colors.1 ∨
      patternWord pair reversed kind p = pair.colors.2 := by
  decide +kernel

theorem pattern_not_old : ∀ (pair : TaitColorPair) (reversed kind : Bool) (x : Fin 3 → Color),
    ¬ OldExtension (patternWord pair reversed kind) x := by
  intro pair reversed kind x
  cases kind <;> simp [patternWord,OldExtension,ProperColorTriple]

/-- Each of the five possible actual mates supplies a compatible component
union and a literal internal colouring, for both pattern families. -/
theorem plan_correct : ∀ (pair : TaitColorPair) (reversed kind : Bool) (pattern : Fin 5),
    IsComponentUnion (fullMate pattern) (selectedPorts kind pattern) ∧
      NewExtension (rawSwap (patternWord pair reversed kind) pair (selectedPorts kind pattern))
        (completion pair reversed kind pattern) := by
  decide +kernel

/-- Direct extension or one of the two additional ordered colour patterns. -/
def Ready (w : Word) : Prop :=
  (∃ x, NewExtension w x) ∨
    ∃ pair reversed kind, w = patternWord pair reversed kind

universe u
variable {V I P : Type u} [Fintype V] [Fintype I] [Fintype P]
  [DecidableEq V] [DecidableEq I] [DecidableEq P]

def orderedWord (order : Fin 6 ≃ P) {T : PortTangle V I P} (c : Coloring T) : Word :=
  fun p => word c (order p)

noncomputable section

/-- Read the matching from the current field, realize the selected physical
components, and reconstruct the rim with their exact resulting boundary. -/
theorem physical_pattern_repair (T : PortTangle V I P) (order : Fin 6 ≃ P)
    (hcubic : IsCubic T) (c : Coloring T) (proper : IsProper c)
    (pair : TaitColorPair) (reversed kind : Bool)
    (source : orderedWord order c = patternWord pair reversed kind)
    (noncrossing : IsNoncrossingMatching (orderedPhysicalMate order T hcubic c proper pair)) :
    ∃ d : Coloring T, History T c d ∧ IsProper d ∧
      ∃ x, NewExtension (orderedWord order d) x := by
  classical
  let mate := orderedPhysicalMate order T hcubic c proper pair
  have allActive (p : Fin 6) : activePort (orderedProperBoundaryWord order c proper) pair p := by
    change orderedWord order c p = pair.colors.1 ∨ orderedWord order c p = pair.colors.2
    rw [source]
    exact pattern_active pair reversed kind p
  have full : FullMatching mate := by
    refine ⟨?_,?_,noncrossing⟩
    · exact orderedPhysicalMate_involutive order T hcubic c proper pair
    · intro p
      exact (orderedPhysicalMate_isActiveMatching order T hcubic c proper pair p).2.2.1
        (allActive p)
  obtain ⟨pattern,same⟩ := full_matching_exhaustive mate full
  let selected := selectedPorts kind pattern
  have union : IsComponentUnion mate selected := by
    rw [same]
    exact (plan_correct pair reversed kind pattern).1
  let physical := physicalSelectedPorts order selected
  have closed : ∀ p, p ∈ physical ↔ physicalMate T hcubic c proper pair p ∈ physical := by
    intro p
    simpa [physical,mate,orderedPhysicalMate] using union (order.symm p)
  let d := boundarySwitch T c pair physical
  have history : History T c d := boundarySwitch_history T c pair physical
  have changed : orderedWord order d = rawSwap (patternWord pair reversed kind) pair selected := by
    funext p
    have actual := congrFun (boundarySwitch_word T hcubic c proper pair physical closed) (order p)
    have here := congrFun source p
    change word c (order p) = patternWord pair reversed kind p at here
    simp only [physical,mem_physicalSelectedPorts_iff,Equiv.symm_apply_apply,here] at actual
    exact actual
  refine ⟨d,history,History.isProper T history proper,completion pair reversed kind pattern,?_⟩
  rw [changed]
  exact (plan_correct pair reversed kind pattern).2

theorem physical_ready_repair (T : PortTangle V I P) (order : Fin 6 ≃ P)
    (hcubic : IsCubic T) (c : Coloring T) (proper : IsProper c)
    (ready : Ready (orderedWord order c))
    (noncrossing : ∀ pair, IsNoncrossingMatching (orderedPhysicalMate order T hcubic c proper pair)) :
    ∃ d : Coloring T, History T c d ∧ IsProper d ∧
      ∃ x, NewExtension (orderedWord order d) x := by
  rcases ready with ⟨x,extension⟩ | ⟨pair,reversed,kind,source⟩
  · exact ⟨c,.nil c,proper,x,extension⟩
  · exact physical_pattern_repair T order hcubic c proper pair reversed kind source
      (noncrossing pair)

theorem literal_rim {w : Word} {x : Fin 9 → Color} (extension : NewExtension w x) :
    Nonempty (Col expanded w) :=
  ⟨⟨newField w x,(new_proper_iff w x).mpr extension,rfl⟩⟩

/-- An arbitrary physical preparation and the finishing phase compose
through the same complete current colouring. Intermediate words may leave
the smaller path relation. -/
theorem prefix_ready_repair (T : PortTangle V I P) (order : Fin 6 ≃ P)
    (hcubic : IsCubic T) (initial current : Coloring T) (proper : IsProper initial)
    (preparation : History T initial current) (ready : Ready (orderedWord order current))
    (noncrossing : ∀ (d : Coloring T) (hd : IsProper d) pair,
      IsNoncrossingMatching (orderedPhysicalMate order T hcubic d hd pair)) :
    ∃ d : Coloring T, History T initial d ∧ IsProper d ∧
      Nonempty (Col expanded (orderedWord order d)) := by
  have currentProper := History.isProper T preparation proper
  obtain ⟨d,finishing,properD,x,extension⟩ :=
    physical_ready_repair T order hcubic current currentProper ready
      (noncrossing current currentProper)
  exact ⟨d,History.trans T preparation finishing,properD,literal_rim extension⟩

/-- Supplying a ready field in the actual class is equivalent to repairing
the literal rim. This reformulates the selection target without weakening it. -/
theorem class_ready_iff_rim (T : PortTangle V I P) (order : Fin 6 ≃ P)
    (hcubic : IsCubic T) (initial : Coloring T) (proper : IsProper initial)
    (noncrossing : ∀ (d : Coloring T) (hd : IsProper d) pair,
      IsNoncrossingMatching (orderedPhysicalMate order T hcubic d hd pair)) :
    (∃ current, History T initial current ∧ Ready (orderedWord order current)) ↔
      ∃ d, History T initial d ∧ IsProper d ∧
        Nonempty (Col expanded (orderedWord order d)) := by
  constructor
  · rintro ⟨current,preparation,ready⟩
    exact prefix_ready_repair T order hcubic initial current proper preparation ready noncrossing
  · rintro ⟨d,history,_,⟨rim⟩⟩
    exact ⟨d,history,Or.inl ⟨_,extension_of_new_col rim⟩⟩

section GraphBacked

open SimpleGraphDartRotation GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24RotationCutDartDecomposition
open GoertzelV24VertexSideOpenTangle GoertzelV24VertexSidePrimalKempeTrail

variable {V₁ : Type*} [Fintype V₁] [DecidableEq V₁]
  {G : SimpleGraph V₁} [DecidableRel G.Adj]

/-- Cyclic first-return geometry supplies the actual noncrossing matching
at every current field of a spherical cubic shore. No matching or
successful component is chosen as an independent hypothesis. -/
theorem spherical_shore_repair
    (graphData : Data G)
    (htwoSided : OrbitFacesTwoSided graphData.toRotationSystem)
    (hdual : (interiorDualGraph (orbitFaceBoundary graphData.toRotationSystem)
      (Finset.univ : Finset (OrbitFace graphData.toRotationSystem))).Connected)
    (hconnected : G.Connected)
    (hsphere : OrbitSphericalCubicMapData graphData.toRotationSystem)
    (hcubic : graphData.toRotationSystem.IsCubic)
    (hrotation : VertexRotationCyclic graphData.toRotationSystem)
    (keep : V₁ → Prop)
    (hcomplementConnected : (G.induce {vertex | ¬keep vertex}).Connected)
    (data : SixPortCyclicBondBoundaryData graphData.toRotationSystem keep)
    (outer : RetainedDart graphData.toRotationSystem keep)
    (initial current : Coloring (vertexSidePortTangle graphData keep outer))
    (proper : IsProper initial)
    (preparation : History (vertexSidePortTangle graphData keep outer) initial current)
    (ready : Ready (orderedWord data.order current)) :
    ∃ d : Coloring (vertexSidePortTangle graphData keep outer),
      History (vertexSidePortTangle graphData keep outer) initial d ∧ IsProper d ∧
        Nonempty (Col expanded (orderedWord data.order d)) := by
  apply prefix_ready_repair (vertexSidePortTangle graphData keep outer) data.order
    (isCubic_vertexSidePortTangle graphData keep outer hcubic) initial current proper preparation ready
  intro d hd pair
  exact orderedPhysicalMate_isNoncrossing graphData htwoSided hdual hconnected hsphere
    hcubic hrotation keep hcomplementConnected data outer d hd pair

end GraphBacked

end

end L0RimCoclosure
