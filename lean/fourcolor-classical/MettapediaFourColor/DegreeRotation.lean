import MettapediaFourColor.DegreeParallel

/-!
# Allow parallel edges in a strict smaller-map call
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

open EulerianSphere

omit [DecidableEq V] in
theorem smaller_rotation (ih : StarSmaller G) (n : ℕ) :
    ∀ {U F : Type} [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F]
      (T : RotationSystem.{0, 0, 0} U F), Geometry T → Nat.card T.D = n →
      Nat.card T.D < Nat.card G.Dart → ∀ e : U ↪ V,
      (∀ v, degree T v ≤ G.degree (e v)) →
      (∀ x y, G.Adj (e x) (e y) → (rotationPrimalGraph T).Adj x y) →
      TracksAll G (rotationPrimalGraph T) e → (rotationPrimalGraph T).Colorable 4 := by
  induction n using Nat.strong_induction_on
  rename_i n step
  intro U F _ _ _ _ T geo count strict e bound keep fringe
  have sm : DegreeParallel.Smaller T := by
    intro W J _ _ _ _ S ok lt i le prev loss
    exact step _ (lt.trans_eq count) S ok rfl (lt.trans strict) (i.trans e)
      (fun v => (le v).trans (bound (i v))) (fun x y h => prev x y (keep _ _ h))
      (loss.comp fringe prev)
  rcases DegreeParallel.simple_or_colourable T geo sm with simple | solved
  · have less : Nat.card (rotationPrimalGraph T).Dart < Nat.card G.Dart := by
      rw [← Nat.card_congr (NativeSimpleRealization.dartEquiv T simple)]
      exact strict
    refine ih _ _ (NativeSimpleRealization.sphere T simple geo) less e (fun v => ?_)
      (fun x y _ _ => keep x y) fringe.tracks
    rw [ncardDegree,ncardDegree]
    exact ((rotationPrimalGraph T).degree_instance_independent v _ _).trans_le
      ((NativeSimpleRealization.degree T simple v).trans_le (bound v))
  exact solved

omit [DecidableEq V] in
theorem StarSmaller.on_rotation {U F : Type} [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F]
    (ih : StarSmaller G) (T : RotationSystem.{0, 0, 0} U F) (geo : Geometry T)
    (strict : Nat.card T.D < Nat.card G.Dart) (e : U ↪ V)
    (bound : ∀ v, degree T v ≤ G.degree (e v))
    (keep : ∀ x y, G.Adj (e x) (e y) → (rotationPrimalGraph T).Adj x y) (fringe : TracksAll G (rotationPrimalGraph T) e) :
    Nonempty ((rotationPrimalGraph T).Coloring Color) := by
  obtain ⟨k⟩ := smaller_rotation ih _ T geo rfl strict e bound keep fringe
  let palette : Fin 4 ↪ Color :=
    (Fintype.equivFinOfCardEq (by decide : Fintype.card Color = 4)).symm.toEmbedding
  exact ⟨(rotationPrimalGraph T).recolorOfEmbedding palette k⟩

end
end FourColor.FourCycleDescent
