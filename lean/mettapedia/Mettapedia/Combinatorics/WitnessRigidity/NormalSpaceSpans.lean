import Mettapedia.Combinatorics.WitnessRigidity.NormalSpaceSquare

/-!
# The radial and vertical spans meet only at zero
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.NormalSpace
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}

variable [Fintype I]

theorem disjoint (p : Test d L B) (s : signs c) :
    Disjoint (RSpace L B c) (VSpace L B c) := by
  obtain ⟨u,T,ind,r,h⟩ := rigidity d L B p.sep c s (p.cap c s)
  let J := (jacobian L B c).rangeRestrict
  let w := select u (radial J c) (vertical J)
  let W : I → Y := fun i => w i
  have lin : LinearIndependent F W := ind.map' (jacobian L B c).range.subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have cut : Disjoint {k | u k = true} {k | u k = false} :=
    Set.disjoint_left.mpr fun _ l q => Bool.noConfusion (Eq.trans (Eq.symm l) q)
  apply (lin.disjoint_span_image cut).mono
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases v : A L B c i = 0
    · exact v.symm ▸ (Submodule.zero_mem _)
    apply Submodule.subset_span
    cases t : u i
    · have a : radial J c i ≠ 0 := fun e => v (congrArg Subtype.val e)
      have b : vertical J i ≠ 0 := by simpa [select,t] using ind.ne_zero i
      obtain ⟨j,g⟩ := r.partner a b
      have m : u j = true := by simpa [t] using h.colors g
      exact ⟨j,m,by simp only [W,w,select,m,↓reduceIte];exact congrArg Subtype.val (r.block h g m).1.symm⟩
    exact ⟨i,t,by simp [W,w,select,t,J,A,radial]⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases v : D L B c i = 0
  · exact v.symm ▸ (Submodule.zero_mem _)
  have b : vertical J i ≠ 0 := fun e => v (congrArg Subtype.val e)
  obtain ⟨j,m,⟨t,_,e⟩,_⟩ := locate ind r h b
  have eq : D L B c i = t • W j := congrArg Subtype.val e
  rw [eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,m,rfl⟩)

end Mettapedia.Combinatorics.WitnessRigidity.NormalSpace
