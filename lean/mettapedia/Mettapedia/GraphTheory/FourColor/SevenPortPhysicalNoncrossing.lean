import Mettapedia.GraphTheory.FourColor.GoertzelV24PhysicalKempeNoncrossingClosure
import Mettapedia.GraphTheory.FourColor.L0WiredCapFinite

/-! # Physical noncrossing in seven cyclic port coordinates

The matching is obtained from the current physical components. The
spherical separator theorem excludes alternating endpoints in different
components. Seven-port coordinates retain inactive fixed points.
-/

namespace Mettapedia.GraphTheory.FourColor.SevenPortPhysicalNoncrossing

open Equiv Equiv.Perm
open SimpleGraph
open SimpleGraphDartRotation
open GoertzelV24CyclicBondBoundary
open GoertzelV24FaceDualConnectedness
open GoertzelV24FaceOrbitIncidence
open GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24OpenTangleComposition
open GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24OrbitFaceCurvatureBulk
open GoertzelV24OrbitFaceTwoSided
open GoertzelV24PhysicalKempeNoncrossing
open GoertzelV24PortTangleCommonKempeWeb
open GoertzelV24PortTangleCutParity
open GoertzelV24PortTangleGluing
open GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24RetainedRegionBoundaryOrder
open GoertzelV24RotationCutDartDecomposition
open GoertzelV24VertexSideOpenTangle
open GoertzelV24VertexSidePrimalKempeTrail

noncomputable section

private def leftArcBad (cut separator : Fin 7) (steps : Fin 7) :
    Finset (Fin 7) :=
  Finset.univ.filter fun index =>
    index < steps ∧
      let port := (finRotate 7)^[index.val] (finRotate 7 cut)
      port = cut ∨ port = separator

private def rightArcBad (cut separator right : Fin 7) (steps : Fin 7) :
    Finset (Fin 7) :=
  Finset.univ.filter fun index =>
    index < steps ∧
      let port := (finRotate 7)^[index.val] right
      port = cut ∨ port = separator

private def FiniteArcWitness
    (cut separator left right : Fin 7) : Prop :=
  ∃ leftSteps rightSteps : Fin 7,
    (finRotate 7)^[leftSteps.val] (finRotate 7 cut) = left ∧
    (finRotate 7)^[rightSteps.val] right = cut ∧
    leftArcBad cut separator leftSteps = ∅ ∧
    rightArcBad cut separator right rightSteps = ∅

private theorem finiteArcWitness_of_lt
    (cut left separator right : Fin 7)
    (hcutLeft : cut < left) (hleftSeparator : left < separator)
    (hseparatorRight : separator < right) :
    FiniteArcWitness cut separator left right := by
  fin_cases cut
  all_goals fin_cases left
  all_goals fin_cases separator
  all_goals fin_cases right
  all_goals simp_all only [Fin.mk_lt_mk]
  all_goals try omega
  all_goals unfold FiniteArcWitness
  all_goals decide

private def ArcWitness (cut separator left right : Fin 7) : Prop :=
  ∃ leftSteps rightSteps : Nat,
    (finRotate 7)^[leftSteps] (finRotate 7 cut) = left ∧
    (finRotate 7)^[rightSteps] right = cut ∧
    (∀ index, index < leftSteps →
      let port := (finRotate 7)^[index] (finRotate 7 cut)
      port ≠ cut ∧ port ≠ separator) ∧
    (∀ index, index < rightSteps →
      let port := (finRotate 7)^[index] right
      port ≠ cut ∧ port ≠ separator)

private theorem arcWitness_of_finite
    {cut separator left right : Fin 7}
    (h : FiniteArcWitness cut separator left right) :
    ArcWitness cut separator left right := by
  rcases h with ⟨leftSteps, rightSteps, hleft, hright, hleftAvoid,
    hrightAvoid⟩
  refine ⟨leftSteps.val, rightSteps.val, hleft, hright, ?_, ?_⟩
  · intro index hindex
    have hi : index < 7 := lt_trans hindex leftSteps.isLt
    have hnot : (⟨index, hi⟩ : Fin 7) ∉
        leftArcBad cut separator leftSteps := by
      rw [hleftAvoid]
      simp
    simp [leftArcBad] at hnot
    simpa [finRotate_apply] using hnot hindex
  · intro index hindex
    have hi : index < 7 := lt_trans hindex rightSteps.isLt
    have hnot : (⟨index, hi⟩ : Fin 7) ∉
        rightArcBad cut separator right rightSteps := by
      rw [hrightAvoid]
      simp
    simp [rightArcBad] at hnot
    exact hnot hindex

private theorem arcWitness_of_lt
    (cut left separator right : Fin 7)
    (hcutLeft : cut < left) (hleftSeparator : left < separator)
    (hseparatorRight : separator < right) :
    ArcWitness cut separator left right :=
  arcWitness_of_finite
    (finiteArcWitness_of_lt cut left separator right
      hcutLeft hleftSeparator hseparatorRight)

variable {V E : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E]

structure SevenPortCyclicBondBoundaryData
    (RS : RotationSystem V E) (keep : V → Prop) where
  order : Fin 7 ≃ BoundaryDart RS keep
  successor_eq :
    order.permCongr (finRotate 7) =
      retainedRegionBoundarySuccessor RS keep

namespace SevenPortCyclicBondBoundaryData

variable {RS : RotationSystem V E} {keep : V → Prop}

/-- Forget that the cyclic boundary length was definitionally six. -/
def toCyclicBondBoundaryData
    (data : SevenPortCyclicBondBoundaryData RS keep) :
    CyclicBondBoundaryData RS keep where
  length := 7
  two_le_length := by omega
  order := data.order
  successor_eq := data.successor_eq

end SevenPortCyclicBondBoundaryData

universe u
variable {V₀ I₀ P₀ : Type u}
  [Fintype V₀] [Fintype I₀] [Fintype P₀]
  [DecidableEq V₀] [DecidableEq I₀] [DecidableEq P₀]

noncomputable def orderedPhysicalMate
    (order : Fin 7 ≃ P₀) (T : PortTangle V₀ I₀ P₀)
    (hcubic : IsCubic T) (coloring : Coloring T)
    (hproper : IsProper coloring) (pair : TaitColorPair) : Fin 7 → Fin 7 :=
  fun port => order.symm
    (physicalMate T hcubic coloring hproper pair (order port))

theorem orderedPhysicalMate_involutive
    (order : Fin 7 ≃ P₀) (T : PortTangle V₀ I₀ P₀)
    (hcubic : IsCubic T) (coloring : Coloring T)
    (hproper : IsProper coloring) (pair : TaitColorPair)
    (port : Fin 7) :
    orderedPhysicalMate order T hcubic coloring hproper pair
        (orderedPhysicalMate order T hcubic coloring hproper pair port) = port := by
  apply order.injective
  simp [orderedPhysicalMate,
    physicalMate_involutive T hcubic coloring hproper pair]

theorem physicalMate_order_eq_of_orderedPhysicalMate_eq
    (order : Fin 7 ≃ P₀) (T : PortTangle V₀ I₀ P₀)
    (hcubic : IsCubic T) (coloring : Coloring T)
    (hproper : IsProper coloring) (pair : TaitColorPair)
    {first second : Fin 7}
    (hmatch : orderedPhysicalMate order T hcubic coloring hproper pair first =
      second) :
    physicalMate T hcubic coloring hproper pair (order first) = order second := by
  have htransport := congrArg order hmatch
  simpa [orderedPhysicalMate] using htransport

private def SevenCross (a aa b bb : Fin 7) : Prop :=
  (min a aa < min b bb ∧ min b bb < max a aa ∧ max a aa < max b bb) ∨
  (min b bb < min a aa ∧ min a aa < max b bb ∧ max b bb < max a aa)

private theorem mate_min_eq_max
    (mate : Fin 7 → Fin 7) (hinvolutive : ∀ port, mate (mate port) = port)
    (port : Fin 7) :
    mate (min port (mate port)) = max port (mate port) := by
  by_cases hle : port ≤ mate port
  · rw [min_eq_left hle, max_eq_right hle]
  · have hge : mate port ≤ port := le_of_not_ge hle
    rw [min_eq_right hge, max_eq_left hge, hinvolutive]

private theorem exists_orientedArcWitness_of_chordsCross
    (mate : Fin 7 → Fin 7) (hinvolutive : ∀ port, mate (mate port) = port)
    {first third : Fin 7}
    (hcross : SevenCross first (mate first) third (mate third)) :
    ∃ cut separator left right : Fin 7,
      mate cut = separator ∧ mate left = right ∧
      cut < left ∧ left < separator ∧ separator < right ∧
      ArcWitness cut separator left right := by
  unfold SevenCross at hcross
  rcases hcross with hcross | hcross
  · refine ⟨min first (mate first), max first (mate first),
      min third (mate third), max third (mate third),
      mate_min_eq_max mate hinvolutive first,
      mate_min_eq_max mate hinvolutive third, ?_⟩
    have hcutLeft :
        min first (mate first) < min third (mate third) := by
      exact hcross.1
    have hleftSeparator :
        min third (mate third) < max first (mate first) := by
      exact hcross.2.1
    have hseparatorRight :
        max first (mate first) < max third (mate third) := by
      exact hcross.2.2
    exact ⟨hcutLeft, hleftSeparator, hseparatorRight,
      arcWitness_of_lt _ _ _ _ hcutLeft hleftSeparator hseparatorRight⟩
  · refine ⟨min third (mate third), max third (mate third),
      min first (mate first), max first (mate first),
      mate_min_eq_max mate hinvolutive third,
      mate_min_eq_max mate hinvolutive first, ?_⟩
    have hcutLeft :
        min third (mate third) < min first (mate first) := by
      exact hcross.1
    have hleftSeparator :
        min first (mate first) < max third (mate third) := by
      exact hcross.2.1
    have hseparatorRight :
        max third (mate third) < max first (mate first) := by
      exact hcross.2.2
    exact ⟨hcutLeft, hleftSeparator, hseparatorRight,
      arcWitness_of_lt _ _ _ _ hcutLeft hleftSeparator hseparatorRight⟩

variable {V₁ : Type*} [Fintype V₁] [DecidableEq V₁]
  {G : SimpleGraph V₁} [DecidableRel G.Adj]
local instance graphEdgeSetDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq
open GoertzelV24PhysicalKempeNoncrossingClosure (isCubic_vertexSidePortTangle)

theorem orderedPhysicalMate_isNoncrossing
    (graphData : Data G)
    (htwoSided : OrbitFacesTwoSided graphData.toRotationSystem)
    (hdual : (interiorDualGraph
      (orbitFaceBoundary graphData.toRotationSystem)
      (Finset.univ : Finset (OrbitFace graphData.toRotationSystem))).Connected)
    (hconnected : G.Connected)
    (hsphere : OrbitSphericalCubicMapData graphData.toRotationSystem)
    (hcubic : graphData.toRotationSystem.IsCubic)
    (hrotation : VertexRotationCyclic graphData.toRotationSystem)
    (keep : V₁ → Prop)
    (hcomplementConnected : (G.induce {vertex | ¬keep vertex}).Connected)
    (data : SevenPortCyclicBondBoundaryData
      graphData.toRotationSystem keep)
    (outer : RetainedDart graphData.toRotationSystem keep)
    (coloring : Coloring (vertexSidePortTangle graphData keep outer))
    (hproper : IsProper coloring) (pair : TaitColorPair) :
    L0WiredCapFinite.Noncrossing
      (orderedPhysicalMate data.order
        (vertexSidePortTangle graphData keep outer)
        (isCubic_vertexSidePortTangle graphData keep outer hcubic)
        coloring hproper pair) := by
  let T := vertexSidePortTangle graphData keep outer
  let hcubicT := isCubic_vertexSidePortTangle graphData keep outer hcubic
  let mate := orderedPhysicalMate data.order T hcubicT coloring hproper pair
  intro first third hcross
  have hinvolutive : ∀ port, mate (mate port) = port := by
    intro port
    exact orderedPhysicalMate_involutive
      data.order T hcubicT coloring hproper pair port
  rcases exists_orientedArcWitness_of_chordsCross mate hinvolutive (Or.inl hcross) with
    ⟨cut, separator, left, right, hcutMate, hleftMate,
      hcutLeft, hleftSeparator, hseparatorRight, harcs⟩
  rcases harcs with
    ⟨leftSteps, rightSteps, hleftPort, hrightPort,
      hleftAvoid, hrightAvoid⟩
  have hphysicalCut :
      physicalMate T hcubicT coloring hproper pair (data.order cut) =
        data.order separator :=
    physicalMate_order_eq_of_orderedPhysicalMate_eq
      data.order T hcubicT coloring hproper pair hcutMate
  have hphysicalLeft :
      physicalMate T hcubicT coloring hproper pair (data.order left) =
        data.order right :=
    physicalMate_order_eq_of_orderedPhysicalMate_eq
      data.order T hcubicT coloring hproper pair hleftMate
  have hcutNeSeparator : cut ≠ separator :=
    ne_of_lt (hcutLeft.trans hleftSeparator)
  have hleftNeRight : left ≠ right :=
    ne_of_lt (hleftSeparator.trans hseparatorRight)
  have hcutActive : pairActiveDart coloring pair (Sum.inr (data.order cut)) := by
    by_contra hinactive
    have hself := physicalMate_eq_self_of_inactive
      T hcubicT coloring hproper pair (data.order cut) hinactive
    have horderEq : data.order cut = data.order separator :=
      hself.symm.trans hphysicalCut
    exact hcutNeSeparator (data.order.injective horderEq)
  have hleftActive : pairActiveDart coloring pair (Sum.inr (data.order left)) := by
    by_contra hinactive
    have hself := physicalMate_eq_self_of_inactive
      T hcubicT coloring hproper pair (data.order left) hinactive
    have horderEq : data.order left = data.order right :=
      hself.symm.trans hphysicalLeft
    exact hleftNeRight (data.order.injective horderEq)
  have hcutSpec :=
    (physicalMate_eq_iff_of_active T hcubicT coloring hproper pair
      (data.order cut) (data.order separator) hcutActive).1 hphysicalCut
  have hleftSpec :=
    (physicalMate_eq_iff_of_active T hcubicT coloring hproper pair
      (data.order left) (data.order right) hleftActive).1 hphysicalLeft
  have hdistinctComponents : ¬KempeConnected T coloring pair
      (Sum.inr (data.order cut)) (Sum.inr (data.order left)) := by
    intro hconnectedComponents
    have hcutToLeft :
        physicalMate T hcubicT coloring hproper pair (data.order cut) =
          data.order left :=
      (physicalMate_eq_iff_of_active T hcubicT coloring hproper pair
        (data.order cut) (data.order left) hcutActive).2
        ⟨data.order.injective.ne (ne_of_gt hcutLeft),
          hleftActive, hconnectedComponents⟩
    have hseparatorEqLeft : data.order separator = data.order left :=
      hphysicalCut.symm.trans hcutToLeft
    exact (ne_of_gt hleftSeparator)
      (data.order.injective hseparatorEqLeft)
  exact no_distinct_kempe_components_between_boundary_arcs
    graphData htwoSided hdual hconnected hsphere hcubic hrotation
    keep hcomplementConnected data.toCyclicBondBoundaryData outer coloring pair
    cut separator left right hcutNeSeparator hleftNeRight
    leftSteps rightSteps hleftPort hrightPort hleftAvoid hrightAvoid
    ⟨ne_of_gt hcutLeft, ne_of_lt hleftSeparator⟩
    ⟨ne_of_gt (hcutLeft.trans (hleftSeparator.trans hseparatorRight)),
      ne_of_gt hseparatorRight⟩
    hcutActive hcutSpec.2.1 hleftActive hleftSpec.2.1
    hcutSpec.2.2 hleftSpec.2.2 hdistinctComponents

end
end Mettapedia.GraphTheory.FourColor.SevenPortPhysicalNoncrossing
