import Mettapedia.Combinatorics.WitnessRigidity.LaminarMinorsPaths
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Products and independent increments on a rooted forest

The inverse is rational. The only required denominators in the target
are products along ancestor paths.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LaminarMinors
open Finset Matrix MvPolynomial PrimitiveRows MonomialChart
open scoped Classical

variable {r : ℕ} {σ K R I : Type*}

variable [Field K] {above : σ → Finset σ} {s : Finset σ}

noncomputable def change (K : Type*) [Field K] (above : σ → Finset σ) :
    Poly σ K →+* Poly σ K := eval₂Hom C (increment above X)

@[simp] theorem change_X (i : σ) : change K above (X i) = increment above X i :=
  eval₂Hom_X' _ _ _

@[simp] theorem change_C (b : K) : change K above (C b) = C b :=
  eval₂Hom_C _ _ _

noncomputable def pathSum (K : Type*) [Field K] (s : Finset σ) : Poly σ K :=
  1 + ∑ j ∈ s, X j

theorem pathSum_ne (K : Type*) [Field K] (s : Finset σ) : pathSum K s ≠ 0 := by
  intro eq
  have e := congrArg constantCoeff eq
  simp [pathSum] at e

theorem Path.image (h : Path above s) (K : Type*) [Field K] :
    change K above (pathSum K s) = ∏ j ∈ s, X j := by
  simp only [pathSum,map_add,map_one,map_sum,change_X]
  exact h.telescope _

theorem Forest.injective (h : Forest above) (K : Type*) [Field K] :
    Function.Injective (change K above) := by
  let L := FractionRing (Poly σ K)
  let u := algebraMap (Poly σ K) L
  have inj := IsFractionRing.injective (Poly σ K) L
  let d : σ → L := fun i => u (X i)
  have nz (i : σ) : 1 + ∑ j ∈ above i, d j ≠ 0 := by
    have e : u (pathSum K (above i)) ≠ u 0 := inj.ne (pathSum_ne K _)
    simpa only [pathSum,map_add,map_one,map_sum,map_zero,d] using e
  let v : σ → L := fun i => 1 + d i / (1 + ∑ j ∈ above i, d j)
  let back := eval₂Hom (u.comp C) v
  have cancel : back.comp (change K above) = u := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, change_C,back,eval₂Hom_C]
    intro i
    simp only [RingHom.comp_apply, change_X, increment, map_mul, map_prod, map_sub,
      map_one, back,eval₂Hom_X']
    have pe : ∏ j ∈ above i, v j = 1 + ∑ j ∈ above i, d j := (h i).1.restore d nz
    rw [pe]
    change (1 + d i / _ - 1) * _ = d i
    rw [add_sub_cancel_left,div_mul_cancel₀ _ (nz i)]
  intro a b eq
  apply inj
  change u a = u b
  rw [← cancel,RingHom.comp_apply,RingHom.comp_apply,eq]

theorem Forest.chart (h : Forest above) (K : Type*) [Field K] : Chart (change K above) := by
  refine ⟨h.injective K,change_C,fun i => ?_⟩
  refine ⟨pathSum K (above i),pathSum K (insert i (above i)),?_,?_⟩
  · rw [(h i).1.image]
    exact .prod fun _ _ => .var _
  · rw [(h i).1.image, (Path.step i (h i).1 (h i).2).image,prod_insert (h i).2,mul_comm]

end Mettapedia.Combinatorics.WitnessRigidity.LaminarMinors
