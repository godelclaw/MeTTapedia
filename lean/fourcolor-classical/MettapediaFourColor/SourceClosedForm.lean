import MettapediaFourColor.SourceSignedCycleFilling
import MettapediaFourColor.CycleFaceStokes

/-!
# Internal source cycles have zero integral for every closed dart form

Connected exterior geometry supplies the signed filling. Antisymmetric
forms with zero curl on internal faces therefore integrate to zero on
every supported simple cycle, including for groups with two-torsion.
-/
namespace FourColor.SourceClosedForm

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24PlanarBondBoundaryOrder

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

private theorem zero_or_zero {a b : F2} (different : a ≠ b) : a = 0 ∨ b = 0 := by
  revert a b
  decide

variable {V A : Type} [Fintype V] [DecidableEq V] [AddCommGroup A]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (inside : V → Prop) (outside : (G.induce {v | ¬ inside v}).Connected)

local notation "R" => rotation.toRotationSystem

include sphere outside in
theorem simple_cycle (w : G.Dart → A) (reverse : ∀ d, w d.symm = -w d)
    (closed : ∀ f ∈ orbitFacesAllOnSide R inside, DartFaceStokes.curl R w f = 0)
    {v : V} (p : G.Walk v v) (cycle : p.IsCycle)
    (supported : ∀ u, u ∈ p.support → inside u) : CycleFaceStokes.integral w p = 0 := by
  obtain ⟨labels,pure,boundary,a,b,different,oriented⟩ :=
    SourceSignedCycleFilling.exists_filling rotation sphere inside outside p cycle supported
  let side (f : OrbitFace R) : Prop := labels f ≠ 0
  have supplied (d : G.Dart) (first : side (dartOrbitFace R d))
      (second : ¬side (dartOrbitFace R d.symm)) : d.edge ∈ p.edges := by
    apply (boundary d).mp
    intro same
    apply second
    change labels (dartOrbitFace R d.symm) ≠ 0
    rw [← same]
    exact first
  have closed_side (f : OrbitFace R) (selected : side f) : DartFaceStokes.curl R w f = 0 := by
    apply closed
    by_contra absent
    exact selected (pure f absent)
  rcases zero_or_zero different with first_zero | second_zero
  · have second_nonzero : b ≠ 0 := by
      intro same
      exact different (first_zero.trans same.symm)
    have forward (d : G.Dart) (member : d ∈ p.reverse.darts) :
        side (dartOrbitFace R d) ∧ ¬side (dartOrbitFace R d.symm) := by
      have original : d.symm ∈ p.darts := Walk.mem_darts_reverse.mp member
      have pair := oriented d.symm original
      simp only [Dart.symm_symm] at pair
      change labels (dartOrbitFace R d) ≠ 0 ∧ ¬labels (dartOrbitFace R d.symm) ≠ 0
      rw [pair.1,pair.2,first_zero]
      exact ⟨second_nonzero,not_not_intro rfl⟩
    have zero := CycleFaceStokes.integral_zero rotation p.reverse cycle.isTrail.reverse
      side w reverse (by simpa only [Walk.edges_reverse,List.mem_reverse] using supplied)
      forward closed_side
    rw [CycleFaceStokes.reverse_integral w reverse p,neg_eq_zero] at zero
    exact zero
  · have first_nonzero : a ≠ 0 := by
      intro same
      exact different (same.trans second_zero.symm)
    have forward (d : G.Dart) (member : d ∈ p.darts) :
        side (dartOrbitFace R d) ∧ ¬side (dartOrbitFace R d.symm) := by
      have pair := oriented d member
      change labels (dartOrbitFace R d) ≠ 0 ∧ ¬labels (dartOrbitFace R d.symm) ≠ 0
      rw [pair.1,pair.2,second_zero]
      exact ⟨first_nonzero,not_not_intro rfl⟩
    exact CycleFaceStokes.integral_zero rotation p cycle.isTrail side w reverse
      supplied forward closed_side

end
end FourColor.SourceClosedForm
