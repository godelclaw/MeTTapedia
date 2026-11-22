import MettapediaFourColor.QuadrilateralFillingDegrees
import MettapediaFourColor.NativeTwoFourOddBudget

/-!
# The hub diagonal returns a quadrilateral disk to the native induction domain

The two side tips have degree four, the opposite port has degree three
through five, the hub has degree four through eight, and interior degrees
are five or six. Filling the hub diagonal gives actual spherical geometry,
minimum degree four, offcore upper degree six, remote minimum five, two
four-valent neighbours and at most eleven odd vertices outside the hub.
These are independent geometric fields, without a colouring assumption.
-/
namespace FourColor.QuadrilateralHubCapFrame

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
  (hub : 4 ≤ degree R (ports 0) ∧ degree R (ports 0) ≤ 8)
  (first : degree R (ports 1) = 4)
  (extra : 3 ≤ degree R (ports 2) ∧ degree R (ports 2) ≤ 5)
  (second : degree R (ports 3) = 4)
  (interior : ∀ v, (∀ i, ports i ≠ v) → 5 ≤ degree R v ∧ degree R v ≤ 6)

abbrev filling := QuadrilateralDiagonalPorts.filling R disk simple four ports boundaryPorts 1
abbrev point := QuadrilateralFillingDegrees.point R disk simple four ports boundaryPorts 1

local notation "S" => filling R disk simple four ports boundaryPorts
local notation "P" => point R disk simple four ports boundaryPorts

theorem geometry : Geometry (S) :=
  NativeQuadrilateralFilling.sphere R disk simple four
    (QuadrilateralDiagonalPorts.outerDart R ports boundaryPorts 1)

include edges first second in
theorem boundary_degrees :
    degree (S) (P (ports 0)) = degree R (ports 0) + 1 ∧
    degree (S) (P (ports 1)) = 4 ∧
    degree (S) (P (ports 2)) = degree R (ports 2) + 1 ∧
    degree (S) (P (ports 3)) = 4 := by
  have count (j : Fin 4) := QuadrilateralFillingDegrees.degree R disk simple four ports
    boundaryPorts edges 1 (ports j)
  have a := count 0
  have b := count 1
  have c := count 2
  have d := count 3
  norm_num only [ports.injective.eq_iff,first,second] at a b c d
  exact ⟨a,b,c,d⟩

include edges in
theorem boundary_near (j : Fin 4) (away : j ≠ 0) :
    (rotationPrimalGraph (S)).Adj (P (ports 0)) (P (ports j)) := by
  apply (QuadrilateralFillingDegrees.adjacent R disk simple four ports boundaryPorts edges
    1 (ports 0) (ports j)).mpr
  fin_cases j
  · exact (away rfl).elim
  · exact Or.inl ((edges 0 1).mpr (by decide))
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · exact Or.inl ((edges 0 3).mpr (by decide))

include edges hub first extra second interior in
theorem profile (v : NativeQuadrilateralFilling.Vertex R disk simple four
    (QuadrilateralDiagonalPorts.outerDart R ports boundaryPorts 1)) :
    (v = P (ports 0) ∧ 5 ≤ degree (S) v ∧ degree (S) v ≤ 9) ∨
      (v ≠ P (ports 0) ∧ 4 ≤ degree (S) v ∧ degree (S) v ≤ 6) := by
  obtain ⟨w,rfl⟩ := QuadrilateralFillingDegrees.point_surjective R disk simple four ports
    boundaryPorts 1 v
  have injective := QuadrilateralFillingDegrees.point_injective R disk simple four ports
    boundaryPorts 1
  obtain ⟨a,b,c,d⟩ := boundary_degrees R disk simple four ports boundaryPorts edges first second
  dsimp only [filling,point] at *
  by_cases atBoundary : ∃ i, ports i = w
  · obtain ⟨i,rfl⟩ := atBoundary
    fin_cases i
    · exact Or.inl ⟨rfl,a.symm ▸ Nat.add_le_add_right hub.1 1,
        a.symm ▸ Nat.add_le_add_right hub.2 1⟩
    · exact Or.inr ⟨fun same => (by decide : (1 : Fin 4) ≠ 0)
        (ports.injective (injective same)),b.symm ▸ (by decide : 4 ≤ 4),
        b.symm ▸ (by decide : 4 ≤ 6)⟩
    · exact Or.inr ⟨fun same => (by decide : (2 : Fin 4) ≠ 0)
        (ports.injective (injective same)),c.symm ▸ Nat.add_le_add_right extra.1 1,
        c.symm ▸ Nat.add_le_add_right extra.2 1⟩
    · exact Or.inr ⟨fun same => (by decide : (3 : Fin 4) ≠ 0)
        (ports.injective (injective same)),d.symm ▸ (by decide : 4 ≤ 4),
        d.symm ▸ (by decide : 4 ≤ 6)⟩
  · have off : ∀ i, ports i ≠ w := fun i same => atBoundary ⟨i,same⟩
    have old := interior w off
    have count := QuadrilateralFillingDegrees.degree R disk simple four ports boundaryPorts
      edges 1 w
    simp only [off,ite_false,Nat.add_zero] at count
    exact Or.inr ⟨fun same => off 0 (injective same).symm,by omega,by omega⟩

include edges hub first extra second interior in
theorem minimum : ∀ v, 4 ≤ degree (S) v := by
  intro v
  rcases profile R disk simple four ports boundaryPorts edges hub first extra second interior v
    with higher | lower <;> omega

include edges hub first extra second interior in
theorem upper : ∀ v, v ≠ P (ports 0) → degree (S) v ≤ 6 := by
  intro v away
  rcases profile R disk simple four ports boundaryPorts edges hub first extra second interior v
    with higher | lower
  · exact (away higher.1).elim
  · exact lower.2.2

include edges interior in
theorem remote : ∀ v, v ≠ P (ports 0) →
    ¬ (rotationPrimalGraph (S)).Adj (P (ports 0)) v → 5 ≤ degree (S) v := by
  intro v away distant
  obtain ⟨w,rfl⟩ := QuadrilateralFillingDegrees.point_surjective R disk simple four ports
    boundaryPorts 1 v
  have off (j : Fin 4) : ports j ≠ w := by
    intro same
    by_cases zero : j = 0
    · exact away (congrArg P ((zero ▸ same).symm))
    · exact distant (same ▸ boundary_near R disk simple four ports boundaryPorts edges j zero)
  have old := (interior w off).1
  have count := QuadrilateralFillingDegrees.degree R disk simple four ports boundaryPorts
    edges 1 w
  dsimp only [filling,point] at *
  omega

include edges hub first extra second interior in
theorem odd_budget : (NativeCoreParity.oddOutside (S) (P (ports 0))).card ≤ 11 := by
  obtain ⟨a,b,c,d⟩ := boundary_degrees R disk simple four ports boundaryPorts edges first second
  have injective := QuadrilateralFillingDegrees.point_injective R disk simple four ports
    boundaryPorts 1
  have different (i j : Fin 4) (away : i ≠ j) : P (ports i) ≠ P (ports j) :=
    fun same => away (ports.injective (injective same))
  apply NativeTwoFourOddBudget.eleven (S) (geometry R disk simple four ports boundaryPorts)
    (P (ports 0)) (P (ports 1)) (P (ports 3))
    (different 1 0 (by decide)) (different 3 0 (by decide))
    (different 1 3 (by decide)) b d
    (upper R disk simple four ports boundaryPorts edges hub first extra second interior)
  omega

include edges first second in
theorem low : ∃ v, (rotationPrimalGraph (S)).Adj (P (ports 0)) v ∧ degree (S) v ≤ 4 := by
  have count := (boundary_degrees R disk simple four ports boundaryPorts edges first second).2.1
  exact ⟨P (ports 1),boundary_near R disk simple four ports boundaryPorts edges 1 (by decide),
    by omega⟩

end
end FourColor.QuadrilateralHubCapFrame
