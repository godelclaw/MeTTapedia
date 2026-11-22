import MettapediaFourColor.QuadrilateralFillingSimplicity
import MettapediaFourColor.QuadrilateralFillingDegrees
import MettapediaFourColor.NativeSourceReturnFrontier

/-!
# Balanced tip-diagonal caps return to the original five/six induction

The old port degrees are six, four, five, four. Filling the tip diagonal
therefore makes all four boundary degrees five or six. Interior vertices
are unchanged. Endpoint simplicity supplies a faithful spherical simple
graph with exactly the native dart count. The source induction is an
explicit hypothesis; no low-neighbour field is asserted for this cap.
-/
namespace FourColor.QuadrilateralSourceReturn

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open TriangularDiskDouble EulerianSphere NativeQuadrilateralFilling

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (disk : DiskGeometry R) (simple : NativeSimpleCore.Simple R)
  (four : (orbitFaceDarts R (outer R)).card = 4) (ports : Fin 4 ↪ V)
  (boundaryPorts : ∀ v, boundary R v ↔ ∃ i, ports i = v)
  (edges : ∀ i j, (rotationPrimalGraph R).Adj (ports i) (ports j) ↔ (cycleGraph 4).Adj i j)

abbrev cap := QuadrilateralDiagonalPorts.filling R disk simple four ports boundaryPorts 0
abbrev point := QuadrilateralFillingDegrees.point R disk simple four ports boundaryPorts 0

local notation "S" => cap R disk simple four ports boundaryPorts
local notation "P" => point R disk simple four ports boundaryPorts

include edges in
theorem simple_cap : NativeSimpleCore.Simple (S) :=
  QuadrilateralFillingSimplicity.ordered_simple R disk simple four ports boundaryPorts edges 0

theorem geometry : Geometry (S) := NativeQuadrilateralFilling.sphere R disk simple four
  (QuadrilateralDiagonalPorts.outerDart R ports boundaryPorts 0)

variable (hub : degree R (ports 0) = 6) (first : degree R (ports 1) = 4)
  (extra : degree R (ports 2) = 5) (second : degree R (ports 3) = 4)
  (interior : ∀ v, (∀ i, ports i ≠ v) → degree R v = 5 ∨ degree R v = 6)

include edges hub first extra second interior in
theorem profile : ∀ v, degree (S) v = 5 ∨ degree (S) v = 6 := by
  intro v
  obtain ⟨w,rfl⟩ := QuadrilateralFillingDegrees.point_surjective R disk simple four ports
    boundaryPorts 0 v
  have count := QuadrilateralFillingDegrees.degree R disk simple four ports boundaryPorts
    edges 0 w
  dsimp only [cap,point] at *
  by_cases atBoundary : ∃ i, ports i = w
  · obtain ⟨i,rfl⟩ := atBoundary
    have boundaryCount (j : Fin 4) := QuadrilateralFillingDegrees.degree R disk simple four
      ports boundaryPorts edges 0 (ports j)
    have a := boundaryCount 0
    have b := boundaryCount 1
    have c := boundaryCount 2
    have d := boundaryCount 3
    norm_num [ports.injective.eq_iff,hub,first,extra,second] at a b c d
    fin_cases i
    · exact Or.inr a
    · exact Or.inl b
    · exact Or.inl c
    · exact Or.inl d
  · have off : ∀ i, ports i ≠ w := fun i same => atBoundary ⟨i,same⟩
    simp only [off,ite_false,Nat.add_zero] at count
    exact count ▸ interior w off

include edges hub first extra second interior in
theorem colourable {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F)
    (strict : Nat.card (S).D < Nat.card parent.D)
    (sources : NativeSourceReturnFrontier.SourceSmaller parent) :
    (rotationPrimalGraph (S)).Colorable 4 := by
  have unique := simple_cap R disk simple four ports boundaryPorts edges
  have sphere := NativeSimpleRealization.sphere (S) unique
    (geometry R disk simple four ports boundaryPorts)
  have degrees : ∀ v, (rotationPrimalGraph (S)).degree v = 5 ∨
      (rotationPrimalGraph (S)).degree v = 6 := by
    intro v
    rw [NativeSimpleRealization.degree (S) unique]
    exact profile R disk simple four ports boundaryPorts edges hub first extra second interior v
  have count : Nat.card (rotationPrimalGraph (S)).Dart = Nat.card (S).D :=
    (Nat.card_congr (NativeSimpleRealization.dartEquiv (S) unique)).symm
  exact sources (rotationPrimalGraph (S)) (NativeSimpleRealization.data (S) unique)
    sphere degrees (count ▸ strict)

end
end FourColor.QuadrilateralSourceReturn
