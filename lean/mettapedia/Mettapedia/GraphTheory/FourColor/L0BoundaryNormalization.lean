import Mettapedia.GraphTheory.FourColor.L0BoundaryNormalizationCases

/-! # Physical normalization to one unresolved six-port pattern

The finite boundary rank is realized by actual current component switches.
Every proper physical six-port colouring reaches the checked rim-finishing
domain or the ordered word `a,b,c,b,a,c`, with three distinct nonzero colours.
The unresolved pattern is a literal smaller-path input. No successful
repair of that remaining pattern is assumed or asserted.
-/

namespace Mettapedia.GraphTheory.FourColor.L0BoundaryNormalization

open Color FullereneL0ColourContract L0RimCoclosure
open GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCutParity GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24PhysicalKempeNoncrossingClosure PortTangleKempeHistory

set_option backward.isDefEq.respectTransparency false

universe u
variable {V I P : Type u} [Fintype V] [Fintype I] [Fintype P]
  [DecidableEq V] [DecidableEq I] [DecidableEq P]

noncomputable section

/-- Reverse the traversal direction while keeping port zero fixed. -/
def reflection : Equiv.Perm (Fin 6) where
  toFun := ![0,5,4,3,2,1]
  invFun := ![0,5,4,3,2,1]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

@[simp] theorem reflection_twice (p : Fin 6) : reflection (reflection p) = p :=
  reflection.left_inv p

theorem reflection_rotate : ∀ p : Fin 6,
    reflection (finRotate 6 (reflection p)) = (finRotate 6)⁻¹ p := by
  decide +kernel

theorem reflection_crossing : ∀ a b c d : Fin 6,
    ChordsCross a b c d →
      ChordsCross (reflection a) (reflection b) (reflection c) (reflection d) := by
  decide +kernel

/-- Noncrossing is insensitive to the direction in which the six original
ports are traversed. The physical field and its port names stay fixed. -/
theorem noncrossing_of_reflected_order (T : PortTangle V I P) (order : Fin 6 ≃ P)
    (hcubic : IsCubic T) (c : Coloring T) (proper : IsProper c) (pair : TaitColorPair)
    (noncrossing : IsNoncrossingMatching
      (orderedPhysicalMate (reflection.trans order) T hcubic c proper pair)) :
    IsNoncrossingMatching (orderedPhysicalMate order T hcubic c proper pair) := by
  have reflected (p : Fin 6) :
      orderedPhysicalMate (reflection.trans order) T hcubic c proper pair (reflection p) =
        reflection (orderedPhysicalMate order T hcubic c proper pair p) := by
    change reflection (order.symm (physicalMate T hcubic c proper pair
      (order (reflection (reflection p))))) = _
    rw [reflection_twice]
    rfl
  intro p q crossing
  apply noncrossing (reflection p) (reflection q)
  rw [reflected,reflected]
  exact reflection_crossing _ _ _ _ crossing

/-- A current matching supplies the decreasing step on the complete field. -/
theorem physical_progress (T : PortTangle V I P) (order : Fin 6 ≃ P)
    (hcubic : IsCubic T) (c : Coloring T) (proper : IsProper c)
    (positive : 0 < rank (orderedWord order c))
    (noncrossing : ∀ pair, IsNoncrossingMatching (orderedPhysicalMate order T hcubic c proper pair)) :
    ∃ d : Coloring T, History T c d ∧ IsProper d ∧
      rank (orderedWord order d) < rank (orderedWord order c) := by
  classical
  let w := orderedProperBoundaryWord order c proper
  obtain ⟨pair,progress⟩ := boundary_progress w positive
  let mate := orderedPhysicalMate order T hcubic c proper pair
  obtain ⟨p,union,decrease⟩ := progress mate
    (orderedPhysicalMate_isActiveMatching order T hcubic c proper pair) (noncrossing pair)
  let selected : Finset (Fin 6) := {p,mate p}
  let physical := physicalSelectedPorts order selected
  have closed : ∀ p, p ∈ physical ↔ physicalMate T hcubic c proper pair p ∈ physical := by
    intro p
    simpa [physical,selected,mate,orderedPhysicalMate] using union (order.symm p)
  let d := boundarySwitch T c pair physical
  have history : History T c d := boundarySwitch_history T c pair physical
  have changed : orderedWord order d = rawSwap (orderedWord order c) pair selected := by
    funext p
    have actual := congrFun (boundarySwitch_word T hcubic c proper pair physical closed) (order p)
    simpa only [d,orderedWord,rawSwap,physical,mem_physicalSelectedPorts_iff,Equiv.symm_apply_apply] using actual
  refine ⟨d,history,History.isProper T history proper,?_⟩
  rw [changed]
  exact decrease

/-- Every proper physical six-port field reaches the checked finishing
domain or the one unresolved equality pattern. All intermediate fields
and their actual current matchings are retained. -/
theorem physical_normalization (T : PortTangle V I P) (order : Fin 6 ≃ P)
    (hcubic : IsCubic T) (initial : Coloring T) (proper : IsProper initial)
    (noncrossing : ∀ (d : Coloring T) (hd : IsProper d) pair,
      IsNoncrossingMatching (orderedPhysicalMate order T hcubic d hd pair)) :
    ∃ current : Coloring T, History T initial current ∧ IsProper current ∧
      (Ready (orderedWord order current) ∨ Locked (orderedWord order current)) := by
  have run : ∀ n : Nat, ∀ (c : Coloring T) (hc : IsProper c), rank (orderedWord order c) = n →
      ∃ current : Coloring T, History T c current ∧ IsProper current ∧
        (Ready (orderedWord order current) ∨ Locked (orderedWord order current)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro c hc value
      by_cases zero : rank (orderedWord order c) = 0
      · let w := orderedProperBoundaryWord order c hc
        have parity : (∑ p, (w p).val) = 0 := by
          change (∑ p : Fin 6, word c (order p)) = 0
          exact (Equiv.sum_comp order (word c)).trans (sum_boundaryWord_eq_zero T hcubic c hc)
        exact ⟨c,.nil c,hc,zero_rank w parity zero⟩
      · obtain ⟨next,step,properNext,decrease⟩ := physical_progress T order hcubic c hc
          (Nat.pos_of_ne_zero zero) (noncrossing c hc)
        obtain ⟨last,history,properLast,terminal⟩ := ih (rank (orderedWord order next))
          (by omega) next properNext rfl
        exact ⟨last,History.trans T step history,properLast,terminal⟩
  exact run _ initial proper rfl

/-- Consume the existing finishing theorem. The surviving alternative
retains the complete current colouring at the unresolved locked word. -/
theorem physical_rim_or_locked (T : PortTangle V I P) (order : Fin 6 ≃ P)
    (hcubic : IsCubic T) (initial : Coloring T) (proper : IsProper initial)
    (noncrossing : ∀ (d : Coloring T) (hd : IsProper d) pair,
      IsNoncrossingMatching (orderedPhysicalMate order T hcubic d hd pair)) :
    ∃ current : Coloring T, History T initial current ∧ IsProper current ∧
      (Nonempty (Col expanded (orderedWord order current)) ∨ Locked (orderedWord order current)) := by
  obtain ⟨current,history,currentProper,ready | locked⟩ :=
    physical_normalization T order hcubic initial proper noncrossing
  · obtain ⟨last,finishing,properLast,x,extension⟩ :=
      physical_ready_repair T order hcubic current currentProper ready (noncrossing current currentProper)
    exact ⟨last,History.trans T history finishing,properLast,Or.inl (literal_rim extension)⟩
  · exact ⟨current,history,currentProper,Or.inr locked⟩

section GraphBacked

open SimpleGraphDartRotation GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24RotationCutDartDecomposition
open GoertzelV24VertexSideOpenTangle GoertzelV24VertexSidePrimalKempeTrail

variable {V₁ : Type*} [Fintype V₁] [DecidableEq V₁]
  {G : SimpleGraph V₁} [DecidableRel G.Adj]

/-- Actual spherical cut geometry supplies the current noncrossing
matchings at every stage of the normalization history. -/
theorem spherical_shore_rim_or_locked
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
    (initial : Coloring (vertexSidePortTangle graphData keep outer))
    (proper : IsProper initial) :
    ∃ current : Coloring (vertexSidePortTangle graphData keep outer),
      History (vertexSidePortTangle graphData keep outer) initial current ∧ IsProper current ∧
      (Nonempty (Col expanded (orderedWord data.order current)) ∨
        Locked (orderedWord data.order current)) := by
  apply physical_rim_or_locked (vertexSidePortTangle graphData keep outer) data.order
    (isCubic_vertexSidePortTangle graphData keep outer hcubic) initial proper
  intro d hd pair
  exact orderedPhysicalMate_isNoncrossing graphData htwoSided hdual hconnected hsphere
    hcubic hrotation keep hcomplementConnected data outer d hd pair

end GraphBacked

end

end Mettapedia.GraphTheory.FourColor.L0BoundaryNormalization
