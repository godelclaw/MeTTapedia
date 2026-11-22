import MettapediaFourColor.LowOuterWheelSupply
import MettapediaFourColor.FiveRimEvenContinuation
import MettapediaFourColor.NativeSimpleRealization

/-!
# Native eight-hub caps consume the geometrically supplied wheel laws

The simple realization retains every native dart and vertex degree.
One degree-four outer vertex is absorbed by the selected wheel hats;
if that vertex has degree five the ordinary all-five wheel applies.
The native parent size and strict induction hypothesis stay explicit.
-/
namespace FourColor.NativeEvenHubContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (simple : NativeSimpleCore.Simple R)
  (geometry : Geometry R) (core tip x : V)
  (edge : (rotationPrimalGraph R).Adj core tip)
  (hub : degree R core = 8)
  (fringe : ∀ v, (rotationPrimalGraph R).Adj core v → degree R v = 5)
  (ordinary : ∀ v, v ≠ core → v ≠ x → degree R v = 5 ∨ degree R v = 6)

local notation "G" => rotationPrimalGraph R
local notation "back" => NativeSimpleRealization.data R simple

def root : (G).Dart := ⟨(core,tip),edge⟩

include simple in
theorem graph_degree (v : V) : (G).degree v = degree R v :=
  ((G).degree_instance_independent v _ _).trans (NativeSimpleRealization.degree R simple v)

include simple in
theorem graph_size {W F : Type}
    [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F) (size : Nat.card R.D ≤ Nat.card parent.D) :
    Nat.card (G).Dart ≤ Nat.card parent.D := by
  have count : Nat.card (G).Dart = Nat.card R.D :=
    (Nat.card_congr (NativeSimpleRealization.dartEquiv R simple)).symm
  exact count ▸ size

include simple geometry edge hub fringe ordinary in
theorem four_colourable (four : degree R x = 4) (second : (G).Adj tip x)
    {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F) (size : Nat.card R.D ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent) : (G).Colorable 4 := by
  let d := root R core tip edge
  have sphere := NativeSimpleRealization.sphere R simple geometry
  have arity : (G).degree d.fst = 2 * 1 + 6 :=
    (graph_degree R simple core).trans hub
  have allFive (v) (adjacent : (G).Adj d.fst v) : (G).degree v = 5 :=
    (graph_degree R simple v).trans (fringe v adjacent)
  have atX : (G).degree x = 4 := (graph_degree R simple x).trans four
  have lower (v) (away : v ≠ d.fst) : 4 ≤ (G).degree v := by
    rw [graph_degree R simple]
    by_cases same : v = x
    · rw [same,four]
    · rcases ordinary v away same with a | b <;> omega
  have upper (v) (away : v ≠ d.fst) : (G).degree v ≤ 6 := by
    rw [graph_degree R simple]
    by_cases same : v = x
    · rw [same,four]
      decide
    · rcases ordinary v away same with a | b <;> omega
  have outside (v) (away : v ≠ d.fst) (different : v ≠ x) : 5 ≤ (G).degree v := by
    rw [graph_degree R simple]
    rcases ordinary v away different with a | b <;> omega
  exact LowOuterWheelSupply.colourable back d sphere arity allFive lower upper x atX outside
    ⟨tip,edge,second⟩ (by decide : 1 ≤ 3) parent (graph_size R simple parent size) smaller

include simple geometry edge hub fringe ordinary in
theorem five_colourable (five : degree R x = 5)
    {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F) (size : Nat.card R.D ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent) : (G).Colorable 4 := by
  let d := root R core tip edge
  have sphere := NativeSimpleRealization.sphere R simple geometry
  have arity : (G).degree d.fst = 2 * 1 + 6 :=
    (graph_degree R simple core).trans hub
  have profile (v) (away : v ≠ d.fst) : (G).degree v = 5 ∨ (G).degree v = 6 := by
    rw [graph_degree R simple]
    by_cases same : v = x
    · exact Or.inl (same ▸ five)
    · exact ordinary v away same
  have minimum (v) : 5 ≤ (G).degree v := by
    by_cases same : v = d.fst
    · rw [same,arity]
      decide
    · rcases profile v same with a | b <;> omega
  let tri := EulerianDartGeometry.triangular (back).toRotationSystem
    (EulerianSphere.ofSimple back sphere)
  have rimFive (i : Fin 8) : (G).degree (PuncturedStarReturns.rim back d i) = 5 :=
    (graph_degree R simple _).trans
      (fringe _ (EvenWheelBoundaryReading.petal_adjacent back d i))
  exact FiveRimEvenContinuation.colourable back d sphere.cyclic arity tri rimFive
    sphere minimum profile (by decide : 1 ≤ 3) parent (graph_size R simple parent size) smaller

end
end FourColor.NativeEvenHubContinuation
