import MettapediaFourColor.CoreTriangleSplitReduction
import MettapediaFourColor.CoreFringeFoldSupply
import MettapediaFourColor.NativeCoreFourFold

/-!
# Euler supplies a core-preserving fold or a native triangle cut

For a simple spherical source in the remote-curvature domain, minimum
degree four forces a four-valent core neighbour. If its prescribed opposite
pair is blocked, the actual chord supplies a smaller native split through
the same core. Otherwise that prescribed pair is a legal native fold.
No choice of a successful colouring or future reduction is assumed.
-/
namespace FourColor.CoreFourValentSupply

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open EulerianSphere EulerianFourStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation) (core : V)

include sphere in
theorem supplied (minimum : ∀ v, 4 ≤ G.degree v)
    (lower : ∀ v, v ≠ core → ¬ G.Adj core v → 5 ≤ G.degree v)
    (few : (CoreFringeCurvature.remoteFive G core).card ≤ 5) :
    ∃ d : G.Dart, ∃ _four : EulerianSphere.degree rotation.toRotationSystem d.fst = 4,
      neighbour rotation.toRotationSystem d 0 = core ∧
      (Nonempty (LegalPair rotation.toRotationSystem d) ∨
        ∃ left right, Nonempty (IntrinsicSphericalAssembly.NativeCut G rotation left right) ∧
          left ∩ right = {d.fst,core,neighbour rotation.toRotationSystem d 2} ∧
          core ∈ left ∩ right ∧
          (∀ v ∈ left ∩ right, v ≠ core → G.Adj core v)) := by
  obtain ⟨v,near,low⟩ := CoreFringeCurvature.spherical_supplier G core rotation sphere lower few
  have four : G.degree v = 4 := by have bound := minimum v; omega
  let d : G.Dart := ⟨(v,core),near.symm⟩
  have first : neighbour rotation.toRotationSystem d 0 = core := rfl
  have nativeFour : EulerianSphere.degree rotation.toRotationSystem d.fst = 4 := by
    rw [EulerianSimpleColouring.degree]
    exact four
  refine ⟨d,nativeFour,first,?_⟩
  by_cases chord : G.Adj core (neighbour rotation.toRotationSystem d 2)
  · have low3 : ∀ x, 3 ≤ G.degree x := fun x => by have bound := minimum x; omega
    obtain ⟨left,right,cut,seam,_⟩ := BlockedCoreTriangle.supplied_cut rotation sphere d
      nativeFour low3 (first ▸ chord)
    rw [first] at seam
    have member : core ∈ left ∩ right := by rw [seam]; simp
    refine Or.inr ⟨left,right,cut,seam,member,?_⟩
    intro x hx different
    rw [seam] at hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact near
    · exact (different rfl).elim
    · exact chord
  · apply Or.inl
    refine ⟨⟨?_,?_⟩⟩
    · exact (BlockedCoreTriangle.neighbour_injective rotation sphere d nativeFour).ne
        (show (0 : Fin 4) ≠ 2 by decide)
    · rw [EulerianSimpleColouring.primal,first]
      exact chord

end
end FourColor.CoreFourValentSupply
