import Mettapedia.Combinatorics.WitnessRigidity.SharedPair
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Exact mixed rank of the common-correction system

For three or more sites the mixed image is a hyperplane. Projecting
it out erases all interactions of the vertical directions within
each single site as well.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Lift

theorem span_polar {X Y : Type*} [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] {q : X → Y} (quad : Quadratic q)
    {A B : Set X} {M : Submodule F Y}
    (gen : ∀ a ∈ A, ∀ b ∈ B, polar q a b ∈ M)
    {u v} (hu : u ∈ Submodule.span F A) (hv : v ∈ Submodule.span F B) :
    polar q u v ∈ M := by
  induction hu using Submodule.span_induction with
  | zero => simp [polar]
  | add _ _ _ _ h g => rw [quad.left]; exact M.add_mem h g
  | smul t u _ h =>
    rw [trit_scale (p := fun x => polar q x v) (fun a b => quad.left a b v)]
    exact M.smul_mem t h
  | mem u hu =>
    induction hv using Submodule.span_induction with
    | zero => simp [polar]
    | add _ _ _ _ h g => rw [quad]; exact M.add_mem h g
    | smul t v _ h =>
      rw [trit_scale (quad u)]
      exact M.smul_mem t h
    | mem v hv => exact gen _ hu _ hv

namespace Shared

variable {I : Type*} [DecidableEq I] [Fintype I] {i j : I}

def letters (i : I) := {u | ∃ a b, a ≠ 0 ∧ u = one i a b}
def site (i : I) := Submodule.span F (letters i)
def mixed (I : Type*) [Fintype I] [DecidableEq I] :=
  Submodule.span F {r | ∃ i j : I, i ≠ j ∧ ∃ u ∈ site i, ∃ v ∈ site j, r = polar system u v}

def graph (I : Type*) [Fintype I] : Submodule F (Output I) where
  carrier := {u | u.2.2 = ∑ i, u.1 i}
  add_mem' {p q} hp hq := by
    change p.2.2 = _ at hp
    change q.2.2 = _ at hq
    simp [hp,hq,sum_add_distrib]
  zero_mem' := by simp
  smul_mem' t p hp := by
    change p.2.2 = _ at hp
    simp [hp,mul_sum]

omit [DecidableEq I] in
theorem graph_iff {p : Output I} : p ∈ graph I ↔ p.2.2 = ∑ i, p.1 i := Iff.rfl

theorem mixed_le : mixed I ≤ graph I := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,ne,u,hu,v,hv,rfl⟩
  apply span_polar quadratic (A := letters i) (B := letters j) _ hu hv
  rintro _ ⟨a,b,_,rfl⟩ _ ⟨c,d,_,rfl⟩
  rw [pair_value ne,graph_iff]
  change (1:F) = ∑ l, (Pi.single i (2:F) l + Pi.single j (2:F) l)
  rw [sum_add_distrib,single_sum,single_sum]
  decide

theorem value_mem (ne : i ≠ j) (b d : F) : value i j b d ∈ mixed I := by
  rw [← pair_value ne 1 b 1 d]
  exact Submodule.subset_span ⟨i,j,ne,_,Submodule.subset_span ⟨1,b,one_ne_zero,rfl⟩,
    _,Submodule.subset_span ⟨1,d,one_ne_zero,rfl⟩,rfl⟩

theorem others (size : 3 ≤ Fintype.card I) (i : I) :
    ∃ j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j,h⟩ := exists_ne i
  obtain ⟨k,_,v⟩ := exists_mem_notMem_of_card_lt_card
    (s := {i,j}) (t := univ) (by rw [card_univ,card_pair h.symm]; omega)
  simp at v
  exact ⟨j,k,h.symm,Ne.symm v.1,Ne.symm v.2⟩

theorem first_mem (size : 3 ≤ Fintype.card I) (i : I) :
    (Pi.single i (1:F),0,1) ∈ mixed I := by
  obtain ⟨j,k,a,b,c⟩ := others size i
  have t := (mixed I).sub_mem ((mixed I).add_mem (value_mem a 0 0) (value_mem b 0 0))
    (value_mem c 0 0)
  convert t using 1
  apply Prod.ext
  · change (Pi.single i 1 : Vec I) = Pi.single i 2 + Pi.single j 2 +
      (Pi.single i 2 + Pi.single k 2) - (Pi.single j 2 + Pi.single k 2)
    rw [show (1:F) = 2+2 by decide,Pi.single_add]
    abel
  simp [value]

theorem second_mem (size : 3 ≤ Fintype.card I) (i : I) :
    (0,Pi.single i (1:F),0) ∈ mixed I := by
  obtain ⟨j,_,a,_⟩ := others size i
  simpa [value,Prod.mk_sub_mk] using (mixed I).sub_mem (value_mem a 1 0) (value_mem a 0 0)

def pack (I : Type*) [Fintype I] : (Vec I × Vec I) →ₗ[F] Output I where
  toFun p := (p.1,p.2,∑ i, p.1 i)
  map_add' _ _ := by simp [sum_add_distrib,Prod.mk_add_mk]
  map_smul' _ _ := by simp [mul_sum,Prod.smul_mk]

theorem pack_mem (size : 3 ≤ Fintype.card I) (p : Vec I × Vec I) :
    pack I p ∈ mixed I := by
  have u := (mixed I).sum_mem (t := univ) fun i _ =>
    (mixed I).add_mem ((mixed I).smul_mem (p.1 i) (first_mem size i))
      ((mixed I).smul_mem (p.2 i) (second_mem size i))
  convert u using 1
  ext j <;> simp [pack,Prod.fst_sum,Prod.snd_sum,sum_apply,Pi.single_apply,mul_ite]

theorem mixed_eq (size : 3 ≤ Fintype.card I) :
    mixed I = (pack I).range := by
  apply le_antisymm
  · intro p h
    exact ⟨(p.1,p.2.1),Prod.ext rfl (Prod.ext rfl (graph_iff.mp (mixed_le h)).symm)⟩
  rintro _ ⟨p,rfl⟩
  exact pack_mem size _

theorem rank (size : 3 ≤ Fintype.card I) :
    finrank F (mixed I) = 2*Fintype.card I := by
  have inj : Function.Injective (pack I) := fun _ _ h =>
    Prod.ext (congrArg (fun q : Output I => q.1) h) (congrArg (fun p : Output I => p.2.1) h)
  rw [mixed_eq size,LinearMap.finrank_range_of_inj inj,finrank_prod,
    finrank_pi,two_mul]

end Shared
end Mettapedia.Combinatorics.WitnessRigidity.Lift
