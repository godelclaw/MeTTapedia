import Mettapedia.Combinatorics.WitnessRigidity.MarkedVolumeRange

/-!
# The extremizers are precisely unions of two-leaf stars
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MarkedVolume
open Finset DynamicCover Profile ForestCut DistinctGraph MarkedLists MarkedTable MarkedWidth
open scoped Classical

variable {V : Type} {E : V → V → Prop} {A s t : Finset V} {v : V}

variable [Fintype V] {X : Type} [Fintype X] {π : X → V}
variable (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
open MenuForce Priced
variable {C : ℕ}

theorem attain (h : Marking π A) (between : Between π E sym irr C) (stars : Stars π E) :
    (leafCut π E sym irr).count = 3^Fintype.card V * 2^A.card ∧
    C = 3^Fintype.card V ∧ (leafCut π E sym irr).count^3 =
      2^(Fintype.card X+Fintype.card V) * C^3 := by
  have all := stars.all h
  subst A
  have size := (double h).mpr stars.2
  have root : Rooted E univ := by
    rintro s ⟨i,hi⟩
    exact ⟨i,hi,fun j _ e => (stars.1 _ _ e).elim,fun _ j _ => stars.1 i j⟩
  have reach : Reaches E univ := fun i => ⟨i,mem_univ _,.refl⟩
  obtain ⟨full,_,cols⟩ := marked_forest sym irr h root reach ℚ
  have eq := le_antisymm (between.2.trans_eq cols)
    (((cut_free sym irr h).mpr root).symm.trans_le between.1)
  simp [capacity] at eq
  refine ⟨full,eq,?_⟩
  rw [full,card_univ,eq,size,mul_pow,← pow_mul,show 2*Fintype.card V + Fintype.card V =
      Fintype.card V * 3 by omega,mul_comm]
  rw [← pow_mul]

theorem extremal (h : Marking π A)
    (full : (leafCut π E sym irr).count = 3^Fintype.card V * 2^A.card)
    (between : Between π E sym irr C) :
    (leafCut π E sym irr).count^3 ≤ 2^(Fintype.card X+Fintype.card V) * C^3 ∧
    ((leafCut π E sym irr).count^3 = 2^(Fintype.card X+Fintype.card V) * C^3 ↔ Stars π E) :=
  ⟨(tight sym irr h full between).1, (tight sym irr h full between).2,
    fun stars => (attain sym irr h between stars).2.2⟩

theorem two_each (i : V) : leavesAt (Prod.fst : V × Bool → V) i = 2 := by
  apply card_eq_two.mpr
  refine ⟨(i,false),(i,true),by simp,?_⟩
  ext ⟨j,b⟩
  cases b <;> simp

theorem examples (V : Type) [Fintype V] :
    Marking (Prod.fst : V × Bool → V) univ ∧
    Stars (Prod.fst : V × Bool → V) (fun _ _ => False) := by
  refine ⟨⟨fun i => ⟨(i,false),rfl⟩,fun i => ⟨?_,fun _ => mem_univ _⟩⟩,fun _ _ => id,two_each⟩
  exact fun _ => ⟨(i,false),(i,true),rfl,rfl,by simp⟩

end Mettapedia.Combinatorics.WitnessRigidity.MarkedVolume
