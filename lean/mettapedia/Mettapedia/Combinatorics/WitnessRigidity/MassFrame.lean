import Mettapedia.Combinatorics.WitnessRigidity.MassLevels

/-!
# Coordinates on a ternary plane
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset
open scoped Classical
open Jet

abbrev P := Point 2
abbrev Form := P →ₗ[F] P →ₗ[F] P

theorem axes {e u : P} (p : e ≠ 0) (q : u ∉ Submodule.span F {e}) :
    ∃ B : P ≃ₗ[F] P, ∀ t, B t = t 0 • e + t 1 • u := by
  let L : P →ₗ[F] P :=
    (LinearMap.toSpanSingleton F P e).comp (LinearMap.proj 0) +
    (LinearMap.toSpanSingleton F P u).comp (LinearMap.proj 1)
  have h : L.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr ?_
    intro t a
    change t 0 • e + t 1 • u = 0 at a
    have d : t 1 = 0 := by
      by_contra v
      apply q
      refine Submodule.mem_span_singleton.mpr ⟨(t 1)⁻¹ * (-t 0),?_⟩
      rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_right a, inv_smul_smul₀ v]
    rw [d,zero_smul,add_zero] at a
    exact coords ((smul_eq_zero.mp a).resolve_right p) d
  exact ⟨LinearEquiv.ofBijective L
    (Finite.injective_iff_bijective.mp (LinearMap.ker_eq_bot.mp h)),fun _ => rfl⟩

theorem plane_sum_eq {M : Type*} [AddCommMonoid M] (w : P → M) :
    ∑ i, w i = ∑ s : F, ∑ t : F, w ![s,t] := by
  let l : F × F → P := fun i => ![i.1,i.2]
  have b : Function.Bijective l :=
    (Fintype.bijective_iff_injective_and_card l).mpr ⟨by
      rintro ⟨i,j⟩ ⟨u,v⟩ h
      exact Prod.ext (congrFun h 0) (congrFun h 1),by simp [P,Point]⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective l b) w,Fintype.sum_prod_type]
  rfl

theorem one_sol (a c z : F) (e : c ≠ 0) :
    ∑ t : F, (if a + t*c = z then 1 else 0 : ℕ) = 1 := by
  have b : Function.Bijective (fun t => a + t*c) :=
    Finite.injective_iff_bijective.mp fun _ _ h => mul_right_cancel₀ e (add_left_cancel h)
  refine (Equiv.sum_comp (Equiv.ofBijective _ b)
    (fun t => if t = z then 1 else 0 : F → ℕ)).trans ?_
  simp

theorem profile (g : P → F) (r : F) (a : F → F)
    (v : ∀ s t : F, g ![s,t] = a s + t*(r-s)) (b : F) :
    #(cell g b) = if b = a r then 5 else 2 := by
  have w (s : F) : ∑ t : F, (if g ![s,t] = b then 1 else 0 : ℕ) =
      if r = s then (if b = a r then 3 else 0) else 1 := by
    simp_rw [v]
    split_ifs with h j
    · simp [← h, j, F]
    · have l : a r ≠ b := Ne.symm j
      simp [← h,l]
    exact one_sol _ _ _ (sub_ne_zero.mpr h)
  have eq : #(cell g b) = ∑ i : P, (if g i = b then 1 else 0 : ℕ) := by
    unfold cell
    rw [card_filter]
    congr 1
    ext x; split_ifs <;> rfl
  rw [eq,plane_sum_eq]
  simp_rw [w]
  have j : #(univ.filter (fun x : F => r = x)) = 1 := by
    rw [card_filter]; simp
  have t := card_filter_add_card_filter_not (s := univ) (fun x : F => r = x)
  rw [j,card_univ,size] at t
  rw [sum_ite]
  simp only [sum_const,smul_eq_mul,j]
  split <;> omega

end Mettapedia.Combinatorics.WitnessRigidity.Mass
