import Mettapedia.Combinatorics.WitnessRigidity.FrameCountTuples

/-!
# An exact hyperplane recurrence for the support of a product of linear forms
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FrameCount
open Finset Submodule Module
open scoped Classical

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [Fintype V] {k n : ℕ}

noncomputable section

def restrictTo (g : V →ₗ[K] K) (f : Fin k → V →ₗ[K] K) :
    Fin k → LinearMap.ker g →ₗ[K] K :=
  fun i => (f i).comp (LinearMap.ker g).subtype

omit [Fintype K] in
theorem inside (g : V →ₗ[K] K) (f : Fin k → V →ₗ[K] K) :
    ((tested f).filter (fun x => ∀ i, g (x i) = 0)).card =
    (tested (restrictTo g f)).card := by
  let W := LinearMap.ker g
  symm
  apply card_bij (fun (t : Fin k → W) _ => W.subtype ∘ t)
  · intro t h
    obtain ⟨a,b⟩ := mem_tested.mp h
    exact mem_filter.mpr ⟨mem_tested.mpr
      ⟨a.map' W.subtype (LinearMap.ker_eq_bot.mpr W.subtype_injective),b⟩,fun i => (t i).property⟩
  · intro x _ y _ e
    exact funext fun i => Subtype.ext (congrFun e i)
  intro x h
  obtain ⟨a,b⟩ := mem_filter.mp h
  obtain ⟨c,d⟩ := mem_tested.mp a
  let t : Fin k → W := fun i => ⟨x i,b i⟩
  exact ⟨t,mem_tested.mpr ⟨LinearIndependent.of_comp W.subtype c,d⟩,rfl⟩

theorem recurrence {g : V →ₗ[K] K} (h : g ≠ 0) (f : Fin k → V →ₗ[K] K) :
    (Fintype.card K : ℚ) * count (Fin.cons g f) =
     (Fintype.card K - 1 : ℚ) *
       (((Fintype.card V : ℚ) - Fintype.card K ^ k) * count f +
        Fintype.card K ^ k * count (restrictTo g f)) := by
  rw [sum_extensions,mul_sum]
  have e := sum_congr (s₁ := tested f) rfl
    (fun x hx => extensions h (mem_tested.mp hx).1)
  rw [e,sum_add_distrib,← sum_filter,inside_sums,sum_const,nsmul_eq_mul]
  unfold count
  ring
  where
    inside_sums :
        ∑ _x ∈ (tested f).filter (fun x => ∀ i, g (x i) = 0),
          (Fintype.card K - 1 : ℚ) * Fintype.card K ^ k =
        count (restrictTo g f) * ((Fintype.card K - 1 : ℚ) * Fintype.card K ^ k) := by
      rw [sum_const,nsmul_eq_mul,inside]
      rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.FrameCount
