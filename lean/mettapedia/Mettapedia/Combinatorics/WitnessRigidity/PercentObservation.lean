import Mettapedia.Combinatorics.WitnessRigidity.PercentLaw

/-!
# Normalized product tests on stable sets of observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

variable {I : Type*} [Fintype I] {m : Bits I → ℝ} {i j : I} {x y : Bits I}
variable {U V : Bits I → Finset I} {T : I → Bits I → ℝ}

/-- A local test is neutral against all side information off its site.
The tests in a row do not use each other's tested coordinates. -/
structure Row (m : Bits I → ℝ) (T : I → Bits I → ℝ) : Prop where
  neutral : ∀ i, (∀ x, T i x = 1) ∨
    ((∀ j, j ≠ i → Ignores (T j) i) ∧
     ∀ f, Ignores f i → ∑ x, m x * (T i x * f x) = ∑ x, m x * f x)

def observedProduct (T : I → Bits I → ℝ) (U : Bits I → Finset I) (x : Bits I) :=
  ∏ i ∈ U x, T i x

omit [Fintype I] in
theorem unread (hu : Stable U) (hi : ∀ j, j ≠ i → Ignores (T j) i) :
    Ignores (fun x => if i ∈ U x then 0 else observedProduct T U x) i := by
  intro x y he
  by_cases hx : i ∈ U x
  · have hy : i ∈ U y := by
      by_contra hn
      have hh := hu y x (fun j hj => he _ (show j ≠ i from by rintro rfl; contradiction))
      exact hn (hh ▸ hx)
    simp [hx,hy]
  · have hh := hu x y (fun j hj => (he _ (show j ≠ i from by rintro rfl; contradiction)).symm)
    simp only [observedProduct,hh,ite_eq_right hx]
    exact prod_congr rfl fun j hj => hi _ (by rintro rfl; contradiction) x y he

theorem Row.expose (h : Row m T) (hu : Stable U) (i : I) :
    (∑ x, m x * observedProduct T (fun y => insert i (U y)) x) = ∑ x, m x * observedProduct T U x := by
  rcases h.neutral i with ht|⟨hi,ht⟩
  · apply sum_congr rfl
    intro x _
    by_cases hx : i ∈ U x <;> simp [observedProduct,hx,ht]
  let f : Bits I → ℝ := fun x => if i ∈ U x then 0 else observedProduct T U x
  have he (x) : m x * observedProduct T (fun y => insert i (U y)) x =
      m x * observedProduct T U x + (m x * (T i x * f x) - m x * f x) := by
    by_cases hx : i ∈ U x
    · simp [f,observedProduct,hx]
    · simp only [f,observedProduct,hx,ite_false,prod_insert,not_false_eq_true]
      ring
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,ht f (unread hu hi),sub_self,add_zero]

theorem Row.extend (h : Row m T) (hu : Stable U) (S : Finset I) :
    (∑ x, m x * observedProduct T (fun y => S ∪ U y) x) = ∑ x, m x * observedProduct T U x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S _ ih =>
    have hv : Stable (fun y => S ∪ U y) := by
      intro x y he
      simp only [hu x y (fun j hj => he j (mem_union_right _ hj))]
    simpa only [insert_union] using (h.expose hv i).trans ih

/-- Stable observations preserve normalization, including observations
with no specified sequential order. Tests may be signed. -/
theorem Row.observed (h : Row m T) (hm : Distribution m) (hu : Stable U) :
    (∑ x, m x * observedProduct T U x) = 1 := by
  have he : Stable (fun _ : Bits I => (∅ : Finset I)) := fun _ _ _ => rfl
  rw [← h.extend hu univ]
  have same (x : Bits I) : univ ∪ U x = univ := union_eq_left.mpr (subset_univ _)
  simpa [observedProduct,hm.total,same] using h.extend he univ

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
