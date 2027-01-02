import Mettapedia.Combinatorics.WitnessRigidity.ParityMasks
import Mettapedia.Combinatorics.WitnessRigidity.ObservationDegree

/-!
# Nondegeneracy of the pairing on low-degree sign polynomials

Products of raw signs are characters. Distinct characters are
orthogonal and the squared norm is the size of the cube, which
is nonzero in the ternary field.
-/

open Finset Module
open scoped BigOperators
namespace Mettapedia.Combinatorics.WitnessRigidity.Concentration

open Observation

variable {B L : Type*} [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L]
  {d : ℕ} {f g : (B → L → Bool) → F}

def raw (B L : Type*) : Set ((B → L → Bool) → F) :=
  Set.range fun i : B × L => fun x => spin F (x i.1 i.2)

def translate (s x : B → L → Bool) (b : B) (j : L) := x b j ^^ s b j

omit [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L] in
theorem translate_twice (s : B → L → Bool) : Function.Involutive (translate s) := by
  intro x
  funext b j
  simp [translate]

omit [Fintype B] [Fintype L] [DecidableEq B] [DecidableEq L] in
theorem character (hf : f ∈ products (raw B L) d) (s x : B → L → Bool) :
    f (translate s x) = f x * f s ∧ f x * f x = 1 := by
  obtain ⟨n,_,u,h,rfl⟩ := hf
  constructor
  · rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    obtain ⟨p,hp⟩ := h i
    rw [← hp]
    exact spin_xor _ _ _
  rw [← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  obtain ⟨p,hp⟩ := h i
  rw [← hp]
  exact spin_sq _ _

theorem cube_nonzero : (Fintype.card (B → L → Bool) : F) ≠ 0 := by
  simp only [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow]
  exact pow_ne_zero _ (pow_ne_zero _ (by decide : (2 : F) ≠ 0))

theorem characters_orthogonal (hf : f ∈ products (raw B L) d) (hg : g ∈ products (raw B L) d)
    (ne : f ≠ g) : ∑ x, f x * g x = 0 := by
  obtain ⟨s,h⟩ := Function.ne_iff.mp ne
  let c := ∑ x, f x * g x
  have eq : c = c * (f s * g s) := by
    unfold c
    rw [sum_mul]
    refine Fintype.sum_equiv (translate_twice s).toPerm.symm _ _ ?_
    intro x
    let y := translate s x
    have e : x = translate s y := (translate_twice s x).symm
    change f x * g x = f y * g y * (f s * g s)
    conv_lhs => rw [e,(character hf s y).1,(character hg s y).1]
    ring
  have nz : 1 - f s * g s ≠ 0 := by
    refine sub_ne_zero.mpr fun e => h ?_
    calc
      _ = f s * 1 := (mul_one _).symm
      _ = f s * (f s * g s) := congrArg (f s * ·) e
      _ = g s := by rw [← mul_assoc,(character hf s s).2,one_mul]
  exact (mul_eq_zero.mp (show c * (1 - f s * g s) = 0 by rw [mul_sub,mul_one,← eq,sub_self]))
    |>.resolve_right nz

theorem detect (hf : f ∈ power (raw B L) d)
    (orth : ∀ g ∈ power (raw B L) d, ∑ x, f x * g x = 0) : f = 0 := by
  classical
  obtain ⟨c,T,ht,_,eq⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hf
  rw [← eq]
  apply sum_eq_zero
  intro g hg
  have hz := orth g (Submodule.subset_span (ht hg))
  rw [← eq] at hz
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_assoc] at hz
  rw [sum_comm] at hz
  simp_rw [← mul_sum] at hz
  rw [sum_eq_single_of_mem g hg] at hz
  · simp_rw [fun x => (character (ht hg) x x).2,sum_const,card_univ,nsmul_eq_mul,mul_one] at hz
    rw [(mul_eq_zero.mp hz).resolve_right cube_nonzero,zero_smul]
  intro u hu ne
  rw [characters_orthogonal (ht hu) (ht hg) ne,mul_zero]

end Mettapedia.Combinatorics.WitnessRigidity.Concentration
