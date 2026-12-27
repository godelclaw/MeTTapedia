import Mettapedia.Combinatorics.WitnessRigidity.ThreePointPair
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# A minimum family of Boolean statistics for exact sorting
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
open Finset JointTest LinearBudget
open scoped Classical

variable {X I : Type*} [Lattice X]
variable {f : X → ℝ} {x y z : X}

noncomputable section

variable [Fintype X] {p q : X → ℝ}
variable {A : I → X → ℝ}

abbrev Cuts (X : Type*) [Lattice X] := {z : X // Prime z}

def cut (z : Cuts X) := bit (fun a => z.val ≤ a)

theorem cut_exact (hd : Distributes X) : Exact (cut (X := X)) := by
  refine fun _ => iff_test (fun i => upper_modular i.property) ?_
  intro p q hp hq hs ht he
  cases isEmpty_or_nonempty X with
  | inl h => exact funext fun a => (h.false a).elim
  | inr h =>
    obtain ⟨z,_,hz⟩ := exists_minimal (univ_nonempty (α := X))
    have hu (x : X) : z ≤ x := (hz (mem_univ _) (inf_le_left (b := x))).trans inf_le_right
    let j : Cuts X := ⟨z,fun a _ _ => .inl (hu a)⟩
    have hh : cut j = 1 := by funext a; simp [cut,j,bit,hu]
    apply recovered hp hq hs ht _ (by rw [← hh,he j])
    intro x y hn
    obtain ⟨v,hv,hx,hy⟩ := hd.separates x y hn
    exact ⟨(v ≤ ·),fun _ _ h h' => h'.trans h,hx,hy,he ⟨v,hv⟩⟩

theorem cut_independent : LinearIndependent ℝ (cut (X := X)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra! h
  let s := univ.filter (fun i : Cuts X => c i ≠ 0)
  obtain ⟨x,hx⟩ := h
  have hn : s.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨z,hz,hmin⟩ := exists_minimal hn
  apply (mem_filter.mp hz).2
  have hw := congrFun hc z.val
  rw [Finset.sum_apply,sum_eq_single z] at hw
  · simpa [cut,bit] using hw
  · intro j _ hne
    by_cases hj : c j = 0
    · simp [hj]
    have hn' : ¬ j.val ≤ z.val := fun e => hne
      (le_antisymm (show j ≤ z from e) (hmin (mem_filter.mpr ⟨mem_univ _,hj⟩) e))
    simp [cut,bit,hn']
  · simp

theorem Exact.bound [Fintype I] (h : Exact A)
    {J : Type*} [Fintype J] {B : J → X → ℝ} (hb : ∀ j, Modular (B j))
    (hi : LinearIndependent ℝ B) : Fintype.card J ≤ Fintype.card I := by
  choose v hv using fun j => (span.mp h).2.2 (B j) (hb j)
  have he : LinearIndependent ℝ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => Fintype.linearIndependent_iff.mp hi c ?_
    funext x
    rw [Finset.sum_apply]
    have hw (i) := congrFun hc i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hw
    simp only [← hv,charge,Pi.smul_apply,smul_eq_mul,mul_sum,← mul_assoc]
    rw [sum_comm]
    simp [← sum_mul,hw]
  simpa using he.fintype_card_le_finrank

theorem minimum [Fintype I] (h : Exact A) : Fintype.card (Cuts X) ≤ Fintype.card I :=
  h.bound (fun i => upper_modular i.property) cut_independent

end

end Mettapedia.Combinatorics.WitnessRigidity.ThreePoint
