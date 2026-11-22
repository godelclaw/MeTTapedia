import MettapediaFourColor.QuadrilateralFillingDegrees
import MettapediaFourColor.NativeUpperSixOddBudget

/-!
# Short tip-diagonal caps have independent native admission

The hub port has degree four through six, the two tips degree four, and
the opposite port degree three through five. Filling the tip diagonal
keeps every degree at most six. A low hub or opposite port supplies a
low neighbour of either tip, while every remote vertex retains degree
five or six. Euler pays the odd-vertex budget without a colouring input.
-/
namespace FourColor.QuadrilateralTipCapFrame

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
  (hub : 4 ≤ degree R (ports 0) ∧ degree R (ports 0) ≤ 6)
  (first : degree R (ports 1) = 4)
  (extra : 3 ≤ degree R (ports 2) ∧ degree R (ports 2) ≤ 5)
  (second : degree R (ports 3) = 4)
  (interior : ∀ v, (∀ i, ports i ≠ v) → 5 ≤ degree R v ∧ degree R v ≤ 6)

abbrev filling := QuadrilateralDiagonalPorts.filling R disk simple four ports boundaryPorts 0
abbrev point := QuadrilateralFillingDegrees.point R disk simple four ports boundaryPorts 0

local notation "S" => filling R disk simple four ports boundaryPorts
local notation "P" => point R disk simple four ports boundaryPorts

theorem geometry : Geometry (S) := NativeQuadrilateralFilling.sphere R disk simple four
  (QuadrilateralDiagonalPorts.outerDart R ports boundaryPorts 0)

include edges first second in
theorem boundary_degrees :
    degree (S) (P (ports 0)) = degree R (ports 0) ∧
    degree (S) (P (ports 1)) = 5 ∧
    degree (S) (P (ports 2)) = degree R (ports 2) ∧
    degree (S) (P (ports 3)) = 5 := by
  have count (j : Fin 4) := QuadrilateralFillingDegrees.degree R disk simple four ports
    boundaryPorts edges 0 (ports j)
  have a := count 0
  have b := count 1
  have c := count 2
  have d := count 3
  norm_num [ports.injective.eq_iff,first,second] at a b c d
  exact ⟨a,b,c,d⟩

include edges hub first extra second interior in
theorem profile : ∀ v, 3 ≤ degree (S) v ∧ degree (S) v ≤ 6 := by
  intro v
  obtain ⟨w,rfl⟩ := QuadrilateralFillingDegrees.point_surjective R disk simple four ports
    boundaryPorts 0 v
  obtain ⟨a,b,c,d⟩ := boundary_degrees R disk simple four ports boundaryPorts edges first second
  dsimp only [filling,point] at *
  by_cases atBoundary : ∃ i, ports i = w
  · obtain ⟨i,rfl⟩ := atBoundary
    fin_cases i
    · exact ⟨a.symm ▸ (show 3 ≤ degree R (ports 0) by omega),a.symm ▸ hub.2⟩
    · exact ⟨b.symm ▸ (by decide : 3 ≤ 5),b.symm ▸ (by decide : 5 ≤ 6)⟩
    · exact ⟨c.symm ▸ extra.1,c.symm ▸ (show degree R (ports 2) ≤ 6 by omega)⟩
    · exact ⟨d.symm ▸ (by decide : 3 ≤ 5),d.symm ▸ (by decide : 5 ≤ 6)⟩
  · have off : ∀ i, ports i ≠ w := fun i same => atBoundary ⟨i,same⟩
    have old := interior w off
    have count := QuadrilateralFillingDegrees.degree R disk simple four ports boundaryPorts
      edges 0 w
    simp only [off,ite_false,Nat.add_zero] at count
    exact ⟨count.symm ▸ (show 3 ≤ degree R w by omega),count.symm ▸ old.2⟩

include edges in
theorem boundary_near (j : Fin 4) (away : j ≠ 1) :
    (rotationPrimalGraph (S)).Adj (P (ports 1)) (P (ports j)) := by
  apply (QuadrilateralFillingDegrees.adjacent R disk simple four ports boundaryPorts edges
    0 (ports 1) (ports j)).mpr
  fin_cases j
  · exact Or.inl ((edges 1 0).mpr (by decide))
  · exact (away rfl).elim
  · exact Or.inl ((edges 1 2).mpr (by decide))
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)

include edges interior in
theorem remote : ∀ v, v ≠ P (ports 1) →
    ¬ (rotationPrimalGraph (S)).Adj (P (ports 1)) v → 5 ≤ degree (S) v := by
  intro v away distant
  obtain ⟨w,rfl⟩ := QuadrilateralFillingDegrees.point_surjective R disk simple four ports
    boundaryPorts 0 v
  have off (j : Fin 4) : ports j ≠ w := by
    intro same
    by_cases one : j = 1
    · exact away (congrArg P ((one ▸ same).symm))
    · exact distant (same ▸ boundary_near R disk simple four ports boundaryPorts edges j one)
  have count := QuadrilateralFillingDegrees.degree R disk simple four ports boundaryPorts
    edges 0 w
  have old := (interior w off).1
  simp only [off,ite_false,Nat.add_zero] at count
  exact count.symm ▸ old

include edges hub first extra second interior in
theorem odd_budget : (NativeCoreParity.oddOutside (S) (P (ports 1))).card ≤ 12 :=
  NativeUpperSixOddBudget.supplied (S) (geometry R disk simple four ports boundaryPorts)
    (fun v => (profile R disk simple four ports boundaryPorts edges
      hub first extra second interior v).2) (P (ports 1))

include edges first second in
theorem low (small : degree R (ports 0) ≤ 4 ∨ degree R (ports 2) ≤ 4) :
    ∃ v, (rotationPrimalGraph (S)).Adj (P (ports 1)) v ∧ degree (S) v ≤ 4 := by
  obtain ⟨a,_b,c,_d⟩ := boundary_degrees R disk simple four ports boundaryPorts
    edges first second
  rcases small with left | right
  · exact ⟨P (ports 0),boundary_near R disk simple four ports boundaryPorts edges 0
      (by decide),a.symm ▸ left⟩
  · exact ⟨P (ports 2),boundary_near R disk simple four ports boundaryPorts edges 2
      (by decide),c.symm ▸ right⟩

end
end FourColor.QuadrilateralTipCapFrame
