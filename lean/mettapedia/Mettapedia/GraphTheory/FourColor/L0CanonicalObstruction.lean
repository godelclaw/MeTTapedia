import Mettapedia.GraphTheory.FourColor.L0AuxiliaryPathTransport

/-! # Two joint patterns forced by permanent L₀ failure

A canonical retained-path field has three possible proper path readings.
One already extends through the rim. In either remaining reading, avoiding
the finishing domain after every actual switch forces all three exterior
mates. They are read in the same complete field, not chosen independently.

These are necessary conditions on a trapped class. They do not identify a
source separator or assert that every such field is trapped.
-/

namespace Mettapedia.GraphTheory.FourColor.L0CanonicalObstruction

open Color FullereneL0ColourContract L0RimCoclosure
open L0PentagonTrapExtraction L0JunctionPlacement L0AuxiliaryPathTransport
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PhysicalKempeNoncrossingClosure PortTangleKempeHistory PortTangleKempeRestriction
open scoped Matrix

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false

def exteriorWord (kind : Bool) : Word :=
  if kind then ![blue,blue,red,red,red,red] else ![blue,purple,purple,blue,red,red]

def boundaryMate (kind : Bool) (pair : TaitColorPair) : Fin 6 → Fin 6 :=
  match pair with
  | .redBlue => if kind then ![5,2,1,4,3,0] else ![5,1,2,4,3,0]
  | .redPurple => if kind then ![0,1,5,4,3,2] else ![0,5,4,3,2,1]
  | .bluePurple => if kind then ![1,0,2,3,4,5] else ![1,0,3,2,4,5]

/-- A finite decision for the existing finishing domain, using the two
complete scalar seeds rather than enumerating nine independent edge colours. -/
def FinishingTest (w : Word) : Prop :=
  (∃ s z, NewExtension w (seedEdges w s z)) ∨
    ∃ pair reversed kind, w = patternWord pair reversed kind
  deriving Decidable

theorem finishingTest_iff (w : Word) : FinishingTest w ↔ Ready w := by
  constructor
  · rintro (⟨s,z,h⟩ | h)
    · exact Or.inl ⟨_,h⟩
    · exact Or.inr h
  · rintro (⟨x,h⟩ | h)
    · exact Or.inl ⟨x 7,x 8,by simpa only [←extension_seed h] using h⟩
    · exact Or.inr h

private def ActiveMate (kind : Bool) (pair : TaitColorPair) (m : Fin 6 → Fin 6) : Prop :=
  ∀ p, m p ≠ p ↔ exteriorWord kind p = pair.colors.1 ∨ exteriorWord kind p = pair.colors.2

private instance (kind : Bool) (pair : TaitColorPair) (m : Fin 6 → Fin 6) :
    Decidable (ActiveMate kind pair m) := by
  unfold ActiveMate
  infer_instance

private instance (m : Fin 6 → Fin 6) : Decidable (IsNoncrossingMatching m) := by
  unfold IsNoncrossingMatching ChordsCross
  infer_instance

private theorem finite_mate : ∀ (kind : Bool) (pair : TaitColorPair) (m : Equiv.Perm (Fin 6)),
    (∀ p, m (m p) = p) → ActiveMate kind pair m → IsNoncrossingMatching m →
      (∀ p, ¬ FinishingTest (rawSwap (exteriorWord kind) pair {p,m p})) →
        ∀ p, m p = boundaryMate kind pair p := by
  decide +kernel

def pathSpokes : Fin 3 → Fin 3 → Color :=
  ![![purple,purple,blue],![blue,blue,blue],![blue,red,red]]

def pathInside : Fin 3 → Fin 2 → Color :=
  ![![blue,red],![purple,red],![purple,blue]]

def pathReading (i : Fin 3) : Coloring retainedPath :=
  pathField (pathSpokes i) (pathInside i) ![purple,red]

def threeWords (i : Fin 3) : Word :=
  ![blue,pathSpokes i 0,pathSpokes i 1,pathSpokes i 2,red,red]

def retainedReading (kind : Bool) := pathReading (if kind then 2 else 0)

private theorem scalar_path_cases : ∀ s0 s1 s2 x0 x1 : Color,
    ProperColorTriple red s0 x0 → ProperColorTriple x0 s1 x1 →
    ProperColorTriple x1 s2 purple →
      ∃ i : Fin 3, ![s0,s1,s2] = pathSpokes i ∧ ![x0,x1] = pathInside i := by
  unfold ProperColorTriple
  decide +kernel

/-- The complete proper path field is one of three literal readings when
its two exposed end colours are the canonical red and purple. -/
theorem canonical_path_reading (p : Coloring retainedPath) (proper : IsProper p)
    (left : word p (.inr 1) = red) (right : word p (.inr 0) = purple) :
    ∃ i : Fin 3, p = pathReading i := by
  have reconstructed := pathField_proper_iff (fun j => word p (.inl j))
    (fun j => p.color (.inl (j,false))) (fun j => word p (.inr j))
  rw [path_rebuilt] at reconstructed
  obtain ⟨first,middle,last⟩ := reconstructed.mp proper
  rw [left] at first
  rw [right] at last
  obtain ⟨i,spokes,inside⟩ := scalar_path_cases _ _ _ _ _ first middle last
  have hs : (fun j => word p (.inl j)) = pathSpokes i := by
    funext j
    fin_cases j
    · exact congrFun spokes 0
    · exact congrFun spokes 1
    · exact congrFun spokes 2
  have hi : (fun j => p.color (.inl (j,false))) = pathInside i := by
    funext j
    fin_cases j
    · exact congrFun inside 0
    · exact congrFun inside 1
  have he : (fun j => word p (.inr j)) = ![purple,red] := by
    funext j
    fin_cases j
    · exact right
    · exact left
  refine ⟨i,(path_rebuilt p).symm.trans ?_⟩
  rw [hs,hi,he]
  rfl

private theorem middle_reading_extends :
    NewExtension (threeWords 1) ![red,purple,red,purple,red,purple,blue,purple,blue] := by
  decide +kernel

section Auxiliary
variable {V I : Type} (E : PortTangle V I (Fin 6))

theorem word_of_path_reading (c : Coloring (auxiliary E))
    (shape : pentagonWord E c = ![blue,red,purple,red,red]) (i : Fin 3)
    (reading : restrict₂ (reindexed E secondPorts) retainedPath c = pathReading i) :
    word (exteriorView E c) = threeWords i := by
  have seam (j : Fin 3) : word (exteriorView E c) (![1,2,3] j) = pathSpokes i j := by
    have h := congrArg (fun p : Coloring retainedPath => word p (.inl j)) reading
    fin_cases j <;> exact (c.invariant (.inr (.inl _))).symm.trans h
  funext j
  fin_cases j
  · exact congrFun shape 0
  · exact seam 0
  · exact seam 1
  · exact seam 2
  · exact congrFun shape 3
  · exact congrFun shape 4

/-- Avoiding even the present finishing domain removes the middle path
reading. Both surviving words retain their entire actual path colouring. -/
theorem canonical_field_reading (c : Coloring (auxiliary E)) (proper : IsProper c)
    (shape : pentagonWord E c = ![blue,red,purple,red,red])
    (avoid : ¬ Ready (word (exteriorView E c))) :
    ∃ kind : Bool, word (exteriorView E c) = exteriorWord kind ∧
      restrict₂ (reindexed E secondPorts) retainedPath c = retainedReading kind := by
  obtain ⟨i,reading⟩ := canonical_path_reading _
    (isProper_restrict₂ (reindexed E secondPorts) retainedPath proper)
    (congrFun shape 1) (congrFun shape 2)
  have observed := word_of_path_reading E c shape i reading
  fin_cases i
  · exact ⟨false,observed,reading⟩
  · apply False.elim
    apply avoid
    rw [observed]
    exact Or.inl ⟨_,middle_reading_extends⟩
  · exact ⟨true,observed,reading⟩

end Auxiliary

theorem paired_closed (m : Fin 6 → Fin 6) (involutive : Function.Involutive m) (p : Fin 6) :
    IsComponentUnion m {p,m p} := by
  intro q
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl (involutive p)
  · rintro (h | h)
    · exact Or.inr ((involutive q).symm.trans (congrArg m h))
    · exact Or.inl (involutive.injective h)

section Physical
variable {V I : Type} (E : PortTangle V I (Fin 6))
  [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-- Avoiding the six actual component switches already forces the mate;
no assertion about arbitrary later histories is required. -/
theorem physical_mate_forced_of_no_single_switch
    (cubic : IsCubic E) (c : Coloring E) (proper : IsProper c)
    (kind : Bool) (shape : word c = exteriorWord kind) (pair : TaitColorPair)
    (noncrossing : IsNoncrossingMatching (physicalMate E cubic c proper pair))
    (avoidSwitch : ∀ p, ¬ Ready (word (boundarySwitch E c pair
      {p,physicalMate E cubic c proper pair p}))) :
    physicalMate E cubic c proper pair = boundaryMate kind pair := by
  let m := physicalMate E cubic c proper pair
  have inv : Function.Involutive m := physicalMate_involutive E cubic c proper pair
  let permutation : Equiv.Perm (Fin 6) := ⟨m,m,inv,inv⟩
  have active : ActiveMate kind pair m := by
    intro p
    have observed : m p ≠ p ↔ pairActiveDart c pair (.inr p) := by
      constructor
      · intro ne
        by_contra inactive
        exact ne (physicalMate_eq_self_of_inactive E cubic c proper pair p inactive)
      · exact physicalMate_ne_of_active E cubic c proper pair p
    rw [observed]
    change pairActiveColor pair (word c p) ↔ _
    rw [shape]
    simp [pairActiveColor,Color.twoColor]
  have avoid (p : Fin 6) : ¬ FinishingTest (rawSwap (exteriorWord kind) pair {p,m p}) := by
    intro ready
    have h := avoidSwitch p
    rw [boundarySwitch_word E cubic c proper pair {p,m p} (paired_closed m inv p),shape] at h
    exact h ((finishingTest_iff _).mp ready)
  exact funext (finite_mate kind pair permutation inv active noncrossing avoid)

/-- A different actual mate supplies one actual finishing switch, including
its selected current component. Independent matching choices are not used. -/
theorem physical_mate_mismatch_ready
    (cubic : IsCubic E) (c : Coloring E) (proper : IsProper c)
    (kind : Bool) (shape : word c = exteriorWord kind) (pair : TaitColorPair)
    (noncrossing : IsNoncrossingMatching (physicalMate E cubic c proper pair))
    (mismatch : physicalMate E cubic c proper pair ≠ boundaryMate kind pair) :
    ∃ p, Ready (word (boundarySwitch E c pair
      {p,physicalMate E cubic c proper pair p})) := by
  by_contra none
  push Not at none
  exact mismatch (physical_mate_forced_of_no_single_switch E cubic c proper
    kind shape pair noncrossing none)

/-- Permanent avoidance forces the actual mate for each colour pair on
either canonical exterior word. -/
theorem physical_mate_forced (cubic : IsCubic E) (c : Coloring E) (proper : IsProper c)
    (kind : Bool) (shape : word c = exteriorWord kind) (pair : TaitColorPair)
    (noncrossing : IsNoncrossingMatching (physicalMate E cubic c proper pair))
    (trapped : ∀ last, History E c last → ¬ Ready (word last)) :
    physicalMate E cubic c proper pair = boundaryMate kind pair :=
  physical_mate_forced_of_no_single_switch E cubic c proper kind shape pair noncrossing
    (fun p => trapped _ (boundarySwitch_history E c pair _))

/-- One actual class supplies one whole canonical field, its proper path
reading and all three forced exterior mates simultaneously. -/
theorem trapped_class_supplies_joint_profile (cubic : IsCubic E)
    (initial : Coloring E) (proper : IsProper initial)
    (noncrossing : ∀ (c : Coloring E) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) E cubic c hc pair))
    (trapped : ∀ last, History E initial last → ¬ Ready (word last)) :
    ∃ c : Coloring (auxiliary E), ∃ currentProper : IsProper c,
      History E initial (exteriorView E c) ∧
      pentagonWord E c = ![blue,red,purple,red,red] ∧
      ∃ kind : Bool, word (exteriorView E c) = exteriorWord kind ∧
        restrict₂ (reindexed E secondPorts) retainedPath c = retainedReading kind ∧
        ∀ pair, physicalMate E cubic (exteriorView E c)
          (L0AuxiliaryPathTransport.field_proper E c currentProper) pair = boundaryMate kind pair := by
  obtain ⟨c,history,currentProper,shape,junction⟩ :=
    L0AuxiliaryPathTransport.trapped_L0_supplies_exterior_junction E cubic initial proper noncrossing trapped
  have currentTrap (last : Coloring E) (next : History E (exteriorView E c) last) : ¬ Ready (word last) :=
    trapped last (History.trans E history next)
  obtain ⟨kind,wordShape,reading⟩ := canonical_field_reading E c currentProper shape
    (currentTrap _ (.nil _))
  refine ⟨c,currentProper,history,shape,kind,wordShape,reading,?_⟩
  intro pair
  exact physical_mate_forced E cubic (exteriorView E c)
    (L0AuxiliaryPathTransport.field_proper E c currentProper) kind wordShape pair
    (noncrossing _ (L0AuxiliaryPathTransport.field_proper E c currentProper) pair) currentTrap

end Physical

end Mettapedia.GraphTheory.FourColor.L0CanonicalObstruction
