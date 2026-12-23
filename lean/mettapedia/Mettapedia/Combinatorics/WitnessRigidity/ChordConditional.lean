import Mettapedia.Combinatorics.WitnessRigidity.TracePairs

/-!
# Conditional expectations of quadratics are affine at the critical dimension
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord.Moment
open scoped Classical
open Finset Module Locus Trace
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem affine_form {f : Vec J → F} (h : Degree f 1) :
    ∃ (a : F) (L : Vec J →ₗ[F] F), ∀ y, f y = a + L y := by
  let : DecidableEq (Vec J → F) := Classical.typeDecidableEq _
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨t,a,rfl⟩ := mem_image.mp hu
    have l := (mem_filter.mp a).2
    by_cases g : ∀ j, (t j).val = 0
    · exact ⟨1,0,by simp [term,g]⟩
    push Not at g
    obtain ⟨j,n⟩ := g
    classical
    unfold weight at l
    rw [← sum_erase_add _ _ (mem_univ j)] at l
    have hj : (t j).val = 1 := by omega
    have eq (k : J) (e : k ≠ j) : (t k).val = 0 := by
      have m := single_le_sum (f := fun i => (t i).val) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨e,mem_univ _⟩)
      omega
    refine ⟨0,LinearMap.proj j,fun y => ?_⟩
    rw [term,prod_eq_single j (fun k _ e => by rw [eq k e,pow_zero])
      (by simp),hj,pow_one,zero_add]
    rfl
  | zero => exact ⟨0,0,by simp⟩
  | add u v _ _ a b =>
    obtain ⟨c,p,e⟩ := a
    obtain ⟨d,q,g⟩ := b
    exact ⟨c+d,p+q,fun y => by simp [e,g]; abel⟩
  | smul c u _ r =>
    obtain ⟨d,p,e⟩ := r
    exact ⟨c*d,c•p,fun y => by simp [e,mul_add]⟩

variable {Q : Quad (Word I) (Vec J)} {f : Word I → F}

def Project (Q : Quad (Word I) (Vec J)) (f : Word I → F) (a : F) (μ : Vec J →ₗ[F] F) :=
  ∀ h : Vec J → F, avg (fun x => f x * h (Q x x)) =
    avg (fun x => (a + μ (Q x x)) * h (Q x x))

theorem conditional (small : Fintype.card J ≤ Fintype.card I)
    (s : Separated (value 0 0 Q)) (u : Degree f 2) :
    ∃ a μ, Project Q f a μ := by
  let P := value 0 0 Q
  obtain ⟨c,n,e⟩ := constant_count small s
  have t : Degree (push P f) 1 :=
    quadratic_trace (d := 2) (f := f) (b := 0) (L := 0) (Q := Q) (by rw [Fintype.card_sum];omega) u
  obtain ⟨b,L,l⟩ := affine_form t
  let a := c⁻¹*b
  let μ := c⁻¹ • L
  let g (x : Word I) := f x - (a + μ (P x))
  have z (y : Vec J) : push P g y = 0 := by
    have wy := e y
    change (↑(#(univ.filter (fun x => P x = y))) : F) = c at wy
    rw [push_test]
    unfold g
    rw [sum_sub_distrib,← push_test,l]
    have w : ∑ x ∈ univ.filter (fun x => P x = y), (a + μ (P x)) =
        ∑ _x ∈ univ.filter (fun x => P x = y), (a + μ y) :=
      sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    rw [w,sum_const,nsmul_eq_mul,wy]
    simp [a,μ,mul_add,mul_inv_cancel_left₀ n]
  refine ⟨a,μ,fun h => ?_⟩
  have v := vanish_on (factors s) z h
  simp only [g,P,value,LinearMap.zero_apply,zero_add,mul_sub,sub_mul,sum_sub_distrib,
    sub_eq_zero,mul_assoc] at v
  simpa only [avg,mul_assoc] using v

end Mettapedia.Combinatorics.WitnessRigidity.Chord.Moment
