import Mettapedia.Combinatorics.WitnessRigidity.TallyAxes

/-!
# An affine subspace in a measured slice

This is the selection argument of the OpenGoat contributions
409cac8ba66d and 1ea5e5e194d3. Separation is required only on the
chosen slice. The joint columns record the measurement along with
the derivative, so the final restriction loses at most the rank of
the measurement.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Orbit
open Finset Module Cross Cross.Ternary
variable {I Y Z : Type*} [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {c : Word I} {M : Word I →ₗ[F] Z}

def OnSlice (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (M : Word I →ₗ[F] Z) (c : Word I) :=
  ∀ x, legal x → ∀ y, ¬legal y → M x = M c → M y = M c → eval d L B x ≠ eval d L B y

variable [Fintype I] [DecidableEq I]

theorem joint (p : OnSlice d L B M c) (g : signs c) :
    let J := (jacobian L B c).prod M
    Sound F (radial J c) (vertical J) := by
  intro J a b t
  rw [← move_sum] at t
  let w := move c a b
  have v : M w = 0 := congrArg Prod.snd t
  have u := reflected d L B c w (congrArg Prod.fst t)
  have i : M (c+w) = M c := by rw [map_add,v,add_zero]
  have j : M (c-w) = M c := by rw [map_sub,v,sub_zero]
  exact balance g ⟨fun h => Classical.byContradiction fun n => p _ h _ n i j u,
    fun h => Classical.byContradiction fun n => p _ h _ n j i u.symm⟩

omit [DecidableEq I] in
theorem lines (p : OnSlice d L B M c) (g : signs c) :
    ∃ E : (I → F) →ₗ[F] Word I,
      (∀ x, legal (c+E x)) ∧
      Function.Injective (fun x => (jacobian L B c (E x), M (E x))) := by
  classical
  let J := (jacobian L B c).prod M
  obtain ⟨b,h⟩ := transversal (joint p g)
  let E := Fintype.linearCombination F (fun i => Tally.dir c (b i) i)
  have eq (x) : E x = Tally.step c b x 0 := by
    simp [E,Tally.step,Fintype.linearCombination_apply]
  have e (x) : Fintype.linearCombination F (select b (radial J c) (vertical J)) x = J (E x) := by
    rw [eq,Tally.step,map_sum,Fintype.linearCombination_apply]
    apply sum_congr rfl
    intro i _
    cases t : b i <;> simp [select,t,Tally.dir,radial,vertical]
  refine ⟨E,fun x => ?_,fun x y u => h.fintypeLinearCombination_injective ?_⟩
  · rw [eq]
    exact (Tally.ends g b x 0 (by simp)).1
  rw [e,e]
  exact u

omit [DecidableEq I] in
theorem measured (p : OnSlice d L B M c) (g : signs c) :
    ∃ (U : Submodule F (I → F)) (E : U →ₗ[F] Word I),
      Fintype.card I - finrank F M.range ≤ finrank F U ∧
      (∀ x, legal (c+E x) ∧ M (c+E x) = M c) ∧
      Function.Injective (fun x => jacobian L B c (E x)) := by
  obtain ⟨V,a,i⟩ := lines p g
  let U := (M.comp V).ker
  have z (x : U) : M (V x) = 0 := LinearMap.mem_ker.mp x.property
  refine ⟨U,V.comp U.subtype,?_,fun x => ⟨a _,?_⟩,?_⟩
  · have rank := (M.comp V).finrank_range_add_finrank_ker
    have le : (M.comp V).range ≤ M.range := by rintro _ ⟨x,rfl⟩; exact ⟨V x,rfl⟩
    have t := Submodule.finrank_mono le
    rw [finrank_pi] at rank
    unfold U
    omega
  · change M (c+V x) = M c
    rw [map_add,z,add_zero]
  intro x y e
  exact Subtype.ext (i (Prod.ext e ((z x).trans (z y).symm)))

end Mettapedia.Combinatorics.WitnessRigidity.Orbit
