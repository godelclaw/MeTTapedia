import Mettapedia.GraphTheory.FourColor.ColorAlgebra
import MettapediaFourColor.WheelGeometricDomain
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Counting independent binary obstructions to a gradient
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Module

variable {V D A B : Type} [Fintype V] [Fintype D] [Fintype A] [Fintype B]

def test (f : (B → F2) →ₗ[F2] (D → F2)) :
    (B → F2) →ₗ[F2] Dual F2 (D → F2) where
  toFun b :=
    { toFun := fun d => ∑ i, f b i * d i
      map_add' := by intros; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intros
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros
        ring }
  map_add' u v := by
    ext d
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' s u := by
    ext d
    simp [smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Record one bit per primal component and one check per hidden
complementary component. The checks annihilate all gradients. -/
theorem bound (g : (V → F2) →ₗ[F2] (D → F2)) (anchor : A → V)
    (det : ∀ u v, g u = 0 → g v = 0 → (∀ a, u (anchor a) = v (anchor a)) → u = v)
    (f : (B → F2) →ₗ[F2] (D → F2)) (inj : Function.Injective f)
    (zero : ∀ b v, ∑ i, f b i * g v i = 0) :
    Fintype.card V + Fintype.card B ≤ Fintype.card D + Fintype.card A := by
  classical
  let read : LinearMap.ker g →ₗ[F2] (A → F2) :=
    { toFun := fun u a => u.val (anchor a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have one : Function.Injective read := by
    intro u v e
    exact Subtype.ext (det _ _ u.property v.property (congrFun e))
  have two : Function.Injective (test f) := by
    intro u v e
    apply inj
    funext d
    have h := DFunLike.congr_fun e (fun j => if j = d then 1 else 0)
    change ∑ i, f u i * (if i = d then 1 else 0) =
      ∑ i, f v i * (if i = d then 1 else 0) at h
    simpa [mul_ite] using h
  have cut : LinearMap.range (test f) ≤ (LinearMap.range g).dualAnnihilator := by
    rintro _ ⟨b, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨v,rfl⟩
    exact zero b v
  have a := LinearMap.finrank_le_finrank_of_injective one
  have b := Submodule.finrank_mono cut
  have k := LinearMap.finrank_range_of_inj two
  have c := g.finrank_range_add_finrank_ker
  have d := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range g)
  simp only [finrank_pi] at a b c d k
  omega

end
end FourColor.Augment.Local.Port.Vertex.Tally
