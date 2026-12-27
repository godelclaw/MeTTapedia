import Mettapedia.Combinatorics.WitnessRigidity.MenuSumStack

/-!
# Each set of states costs the number of attainable joins
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MenuSum
open Finset Priced JointRank
open scoped Classical

variable {I P X Y : Type*} [Fintype I] [DecidableEq I] [Fintype P]
  {A : I → Type*} [∀ i, Fintype (A i)] {F : Finset (Finset I)}

theorem levels (K : Type*) [Field K] [PartialOrder P] [Fintype X] [Fintype Y]
    [Nonempty Y] (f : X → P) :
    (table K (fun x (z : Y × P) => f x ≤ z.2)).rank = (univ.image f).card := by
  let T := univ.image f
  let a : X → ↥T := fun x => ⟨f x,mem_image_of_mem f (mem_univ _)⟩
  let M := table K (fun i : ↥T => fun b : P => i.val ≤ b)
  have eq : table K (fun x (z : Y × P) => f x ≤ z.2) = M.submatrix a Prod.snd := rfl
  rw [eq]
  have sur : ∀ i : ↥T, ∃ x, a x = i := by
    intro i
    obtain ⟨x,_,e⟩ := mem_image.mp i.property
    exact ⟨x,Subtype.ext e⟩
  obtain ⟨y⟩ := ‹Nonempty Y›
  rw [SwitchCut.sample M a (Prod.snd : Y × P → P) (fun i _ _ => sur i)
    (fun _ z _ => ⟨(y,z),rfl⟩)]
  apply le_antisymm (M.rank_le_card_height.trans_eq (Fintype.card_coe T))
  have sub : M.submatrix id (Subtype.val : ↥T → P) =
      table K (fun i j : ↥T => i ≤ j) := rfl
  have le := Matrix.rank_submatrix_le M id (Subtype.val : ↥T → P)
  rwa [sub,comparison,Fintype.card_coe] at le

variable [SemilatticeSup P] [OrderBot P] (c : ∀ i, A i → P)

def allPass (A : I → Type*) (i : I) (_ : A i) (_ : Unit) := True

def charge (i : I) (x : A i) (_ : Unit) := c i x

noncomputable def joins (s : Finset I) :=
  univ.image fun x : ∀ i, A i => s.sup fun i => c i (x i)

theorem join_rank (K : Type*) [Field K] (s : Finset I) :
    (interaction (allPass A) (charge c) K s).rank = (joins c s).card := by
  let f := fun x : ∀ i, A i => s.sup fun i => c i (x i)
  have eq : interaction (allPass A) (charge c) K s =
      table K (fun x (z : (I → Unit) × P) => f x ≤ z.2) := by
    ext x y
    simp [f,interaction,allPass,charge,table,Finset.sup_le_iff]
  rw [eq,levels]
  rfl

theorem join_sum (K : Type*) [Field K] (down : Downward F) :
    (table K (feasible (allPass A) (charge c) F)).rank =
      ∑ s ∈ F, if s = ∅ then 0 else (joins c s).card := by
  rw [stack _ _ _ down]
  simp only [join_rank]

end Mettapedia.Combinatorics.WitnessRigidity.MenuSum
