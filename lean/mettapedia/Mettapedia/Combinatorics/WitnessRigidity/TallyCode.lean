import Mettapedia.Combinatorics.WitnessRigidity.TallySpan

/-!
# Distinct difference labels from a completed basis
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Tally
open Finset Module Cross Cross.Ternary
variable {I Y T : Type*} [AddCommGroup Y] [Module F Y] [Fintype I] [Fintype T]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y} {c : Word I}

variable [DecidableEq I] {D : Finset I} {m : I → Mode} {b : I → Bool}

def coefficients (D : Finset I) (m : I → Mode) (z : Rows m) : I ⊕ ↥D → F :=
  Sum.elim (fun i => (z i).val.1) (fun i => (z i.val).val.2)

omit [Fintype I] [DecidableEq I] in
theorem outside (p : ∀ i, m i = .double → i ∈ D)
    (z : Rows m) (i : I) (n : i ∉ D) : (z i).val.2 = 0 :=
  (z i).property.resolve_right (fun k => n (p i k.1))

omit [Fintype I] in
theorem reconstruct (p : ∀ i, m i = .double → i ∈ D) :
    Function.Injective (coefficients D m) := by
  intro z t e
  funext i
  apply Subtype.ext
  apply Prod.ext (congrFun e (Sum.inl i))
  by_cases a : i ∈ D
  · exact congrFun e (Sum.inr ⟨i,a⟩)
  rw [outside p z i a, outside p t i a]

theorem values (J : Word I →ₗ[F] Y) (p : ∀ i, m i = .double → i ∈ D) (z : Rows m) :
    Fintype.linearCombination F (join (first J c b) (second J c b) D) (coefficients D m z) =
      J (base c b m z) := by
  rw [Fintype.linearCombination_apply,Fintype.sum_sum_type]
  simp only [base,step,map_sum,map_add,map_smul,sum_add_distrib,coefficients,join,
    Sum.elim_inl,Sum.elim_inr,first,second,spare]
  congr 1
  let f (i : I) := (z i).val.2 • J (dir c (!b i) i)
  change ∑ i ∈ D.attach, f i.val = ∑ i, f i
  rw [Finset.sum_attach]
  exact sum_subset (subset_univ D) fun i _ n => by simp [f,outside p z i n]

theorem distinct {J : Word I →ₗ[F] Y}
    (a : LinearIndependent F (join (first J c b) (second J c b) D))
    (p : ∀ i, m i = .double → i ∈ D) :
    Function.Injective (fun z => J (base c b m z)) := by
  intro z t e
  apply reconstruct p
  apply a.fintypeLinearCombination_injective
  rw [values J p,values J p]
  exact e

end Mettapedia.Combinatorics.WitnessRigidity.Tally
