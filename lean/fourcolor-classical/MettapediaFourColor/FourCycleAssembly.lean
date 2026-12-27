import MettapediaFourColor.FourCycleCore

/-!
# An induction on darts for all spherical triangulations of maximum degree six
-/
namespace FourColor.FourCycleDescent

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open IntrinsicSphericalAssembly IntrinsicCliqueAtoms

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

local notation "R" => rotation.toRotationSystem

/-- A solver for indecomposable spheres only has to handle degree
profiles obtainable by injecting the vertices back into the input. -/
def Solver (A : SimpleGraph V) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W)
    (r : Data B), SphericalSixStarSupply.Sphere B r →
    Below A B → Core B → B.Colorable 4

omit [Fintype V] [DecidableEq V] in
theorem induction_below (solve : Solver G) (n : ℕ) :
    ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      (r : Data H), SphericalSixStarSupply.Sphere H r →
      Below G H → Nat.card H.Dart = n → H.Colorable 4 := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro W _ _ H r s lower count
  have smaller : Smaller H := by
    intro U _ _ K t geo lt m
    exact ih _ (lt.trans_eq count) K t geo (lower.trans m) rfl
  by_contra no
  exact no (solve H r s lower (core r s smaller no))

include sphere in
theorem assemble (solve : Solver G) : G.Colorable 4 :=
  induction_below solve _ G rotation sphere ⟨Function.Embedding.refl _,fun _ => le_rfl⟩ rfl

include sphere in
theorem colourable (upper : ∀ v, G.degree v ≤ 6) : G.Colorable 4 := by
  apply assemble rotation sphere
  intro W _ _ H _ _ below cause
  obtain ⟨i,m⟩ := below
  obtain ⟨v,h⟩ := cause.2.2.2
  have bound := m v
  rw [ncardDegree, ncardDegree] at bound
  exact False.elim (Nat.not_lt_of_ge (bound.trans (upper _)) h)

end
end FourColor.FourCycleDescent
