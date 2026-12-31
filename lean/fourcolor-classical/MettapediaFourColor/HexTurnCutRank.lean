import MettapediaFourColor.HexTurnPick
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear stresses and the two constant fields
-/
namespace FourColor.HexTurn.Net
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Module

variable {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J]

section FieldRank
variable {K : Type} [Field K]

/-- At most one constant scalar is lost by taking differences. -/
private theorem count {Z : Type} [AddCommGroup Z] [Module K Z]
    (T : (X → K) →ₗ[K] Z)
    (ker : ∀ f, T f = 0 → ∀ u v, f u = f v) :
    Fintype.card X ≤ finrank K (LinearMap.range T) + 1 := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => simp
  | inr h =>
    obtain ⟨x⟩ := h
    let atX : (X → K) →ₗ[K] K := LinearMap.proj x
    let read := atX.comp (LinearMap.ker T).subtype
    have inj : Function.Injective read := by
      intro a b eq
      change a.val x = b.val x at eq
      apply Subtype.ext
      funext y
      exact (ker _ a.property y x).trans (eq.trans (ker _ b.property x y))
    have s := LinearMap.finrank_le_finrank_of_injective inj
    have rank := T.finrank_range_add_finrank_ker
    rw [finrank_self] at s
    rw [finrank_pi] at rank
    omega

/-- At the spherical count, orthogonality leaves no missing equations.
Every admissible vector is realized by a common field on X. -/
theorem realize (P : (X → K) →ₗ[K] (J → K))
    (Q : (Y → K) →ₗ[K] (J → K))
    (kp : ∀ f, P f = 0 → ∀ u v, f u = f v)
    (kq : ∀ f, Q f = 0 → ∀ u v, f u = f v)
    (size : Fintype.card J + 2 ≤ Fintype.card X + Fintype.card Y)
    (perp : ∀ f g, P f ⬝ᵥ Q g = 0)
    (d : J → K) (ok : ∀ g, d ⬝ᵥ Q g = 0) : ∃ f, P f = d := by
  classical
  let L := dotProductEquiv K J
  let T := L.toLinearMap.comp P
  have sub : T.range ≤ Q.range.dualAnnihilator := by
    rintro _ ⟨f,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨g,rfl⟩
    exact perp f g
  have bound := count T fun f eq => kp f (L.injective (eq.trans L.map_zero.symm))
  have b := count Q kq
  have r := Subspace.finrank_add_finrank_dualAnnihilator_eq Q.range
  rw [finrank_pi] at r
  have eq := Submodule.eq_of_le_of_finrank_le sub (by omega)
  have incl : L d ∈ T.range := by
    rw [eq,Submodule.mem_dualAnnihilator]
    rintro _ ⟨g,rfl⟩
    exact ok g
  obtain ⟨f,h⟩ := incl
  exact ⟨f,L.injective h⟩

end FieldRank

omit [Fintype X] in
/-- Prescribing one bit either succeeds or has an explicit parity witness. -/
theorem alternative (P : (X → F2) →ₗ[F2] (J → F2)) (i : J) :
    (∃ x, P x i = 1 ∧ ∀ j, j ≠ i → P x j = 0) ∨
    (∃ r : J → F2, r i = 1 ∧ ∀ x, r ⬝ᵥ P x = 0) := by
  classical
  let d : J → F2 := fun j => if i = j then 1 else 0
  by_cases h : d ∈ P.range
  · obtain ⟨x,e⟩ := h
    left
    exact ⟨x,by rw [e]; simp [d],fun j ne => by rw [e]; simp [d,Ne.symm ne]⟩
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff P.range] at h
  push Not at h
  obtain ⟨q,m,n⟩ := h
  obtain ⟨r,rfl⟩ := (dotProductEquiv F2 J).surjective q
  change r ⬝ᵥ d ≠ 0 at n
  have live : r i ≠ 0 := by simpa [dotProduct,d] using n
  right
  exact ⟨r,(by decide : ∀ t : F2, t ≠ 0 → t = 1) _ live,fun x =>
    (Submodule.mem_dualAnnihilator _).mp m _ ⟨x,rfl⟩⟩

end
end FourColor.HexTurn.Net
