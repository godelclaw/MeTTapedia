import Mettapedia.Combinatorics.WitnessRigidity.TallyBasis

/-!
# Counting the available linear directions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Tally
open Finset Module Cross Cross.Ternary
variable {I Y T : Type*} [AddCommGroup Y] [Module F Y] [Fintype I] [Fintype T]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y} {c : Word I}

variable [DecidableEq I]

set_option maxHeartbeats 600000 in
theorem letter_span : ∀ p : F × F, p.1 + p.2 ≠ 0 → ∀ u : F × F,
    ∃ a b : F, a • p + b • ((1,-1) : F × F) = u := by decide

theorem span (J : Word I →ₗ[F] Y) (g : signs c) (b : I → Bool) :
    Submodule.span F (Set.range (Sum.elim (first J c b) (second J c b))) = J.range := by
  let V := Set.range (Sum.elim (first J c b) (second J c b))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i with
    | inl i => exact ⟨dir c (b i) i,rfl⟩
    | inr i => exact ⟨spare c b i,rfl⟩
  rintro _ ⟨u,rfl⟩
  choose r s h using fun i => letter_span _ (g i) (u i)
  have e : move c r s = u := funext h
  rw [← e,move_sum]
  apply Submodule.sum_mem
  intro i _
  have f : first J c b i ∈ V := ⟨Sum.inl i,rfl⟩
  have t : second J c b i ∈ V := ⟨Sum.inr i,rfl⟩
  have both : radial J c i ∈ V ∧ vertical J i ∈ V := by
    cases p : b i
    · simpa [first,second,dir,spare,p,radial,vertical] using And.intro t f
    · simpa [first,second,dir,spare,p,radial,vertical] using And.intro f t
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span both.1))
    (Submodule.smul_mem _ _ (Submodule.subset_span both.2))

theorem basis (sep : ∀ x, legal x → ∀ y, ¬ legal y → eval d L B x ≠ eval d L B y)
    (g : signs c) :
    let J := jacobian L B c
    ∃ (b : I → Bool) (D : Finset I),
      LinearIndependent F (join (first J c b) (second J c b) D) ∧
        finrank F J.range = Fintype.card I + D.card := by
  intro J
  obtain ⟨b,h⟩ := choose_axes sep g
  obtain ⟨D,k,v⟩ := complete h (second J c b)
  rw [span J g] at v
  exact ⟨b,D,k,v⟩

end Mettapedia.Combinatorics.WitnessRigidity.Tally
