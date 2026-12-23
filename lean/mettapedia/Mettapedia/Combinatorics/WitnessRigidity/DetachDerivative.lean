import Mettapedia.Combinatorics.WitnessRigidity.DetachShort

/-!
# The remaining sites still have centres with two nonzero columns
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Detach
open scoped Classical Pointwise
open Module Cross Cross.Ternary SumFactor
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y} {i j : I}

variable [Fintype I] {S : Finset I}

theorem between (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (q : ∀ i ∈ S, quietAt L B i) (x : Word I) (y : Word (Rest S)) :
    crossTerm B (x - pad S (cut S x)) (pad S y) = 0 := by
  let p := x - pad S (cut S x)
  have e : x - pad S (cut S x) = ∑ i, slot i ((p i).1+(p i).2,(p i).1) := by
    ext j <;> simp [slot,Finset.sum_apply,Pi.single_apply,p]
  rw [e]
  simp only [crossTerm,map_sum,LinearMap.sum_apply,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  by_cases n : i ∈ S
  · have h : crossTerm B (pad S y) (horizontal i) = 0 :=
      outside sep (q i n) (pad_zero y n) true
    have v : crossTerm B (pad S y) (upright i) = 0 :=
      outside sep (q i n) (pad_zero y n) false
    rw [add_comm]
    simp only [slot_eq,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
    rw [add_add_add_comm,← smul_add,← smul_add]
    simp only [crossTerm] at h v
    rw [h,v,smul_zero,smul_zero,add_zero]
  have z : p i = 0 := sub_eq_zero.mpr (pad_apply (cut S x) ⟨i,n⟩).symm
  simp [z,slot_eq]

theorem derivative (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (q : ∀ i ∈ S, quietAt L B i) (x : Word I) (y : Word (Rest S)) :
    jacobian (L.comp (pad S)) (B.compl₁₂ (pad S) (pad S)) (cut S x) y =
      jacobian L B x (pad S y) := by
  change jacobian L B (pad S (cut S x)) (pad S y) = _
  have t := jac_add L B (pad S (cut S x)) (x - pad S (cut S x)) (pad S y)
  rw [add_sub_cancel,between sep q,add_zero] at t
  exact t.symm

omit [Fintype I] in
theorem single (j : Rest S) (z : Letter) :
    pad S (Pi.single j z) = Pi.single (j : I) z := by
  funext k
  by_cases n : k ∈ S
  · have h : k ≠ (j : I) := fun e => j.property (e ▸ n)
    rw [pad_zero _ n,Pi.single_eq_of_ne h]
  rw [show pad S (Pi.single j z) k = (Pi.single j z : Word (Rest S)) ⟨k,n⟩ from pad_apply (Pi.single j z) ⟨k,n⟩]
  simp [Pi.single_apply,Subtype.ext_iff]

theorem lift (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (q : ∀ i ∈ S, quietAt L B i) (j : Rest S)
    (h : quietAt (L.comp (pad S)) (B.compl₁₂ (pad S) (pad S)) j) :
    quietAt L B j := by
  intro c g
  have t := h (cut S c) (fun k => g k)
  simp only [vertical,radial,derivative sep q,single] at t
  exact t

end Mettapedia.Combinatorics.WitnessRigidity.Detach
