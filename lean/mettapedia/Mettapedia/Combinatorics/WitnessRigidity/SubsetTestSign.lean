import Mettapedia.Combinatorics.WitnessRigidity.SubsetTestComplete
import Mettapedia.Combinatorics.WitnessRigidity.SubsetTestDisjoint

/-!
# The subset test at sign is a scalar times the Kneser matrix
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
open Matrix Finset EdgeRank Equiv
open scoped Classical

variable {K V : Type*} [Field K] [Fintype V] [DecidableEq V] {t d : ℕ}

open Sum

abbrev Pair (t : ℕ) := Fin t ⊕ Fin t
abbrev Frame (V : Type*) (t d : ℕ) := Pair t ⊕ Fin d ≃ V

noncomputable def order (I : Slice V t) : Fin t ≃ I.val :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe I.val).trans I.property)).symm

noncomputable def pick (I : Slice V t) (i : Fin t) : V := order I i

omit [Fintype V] [DecidableEq V] in
theorem pick_inj (I : Slice V t) : Function.Injective (pick I) :=
  Subtype.val_injective.comp (order I).injective

omit [Fintype V] [DecidableEq V] in
theorem pick_mem (I : Slice V t) (i : Fin t) : pick I i ∈ I.val := (order I i).property

omit [Fintype V] [DecidableEq V] in
theorem pick_surj {I : Slice V t} {v : V} (h : v ∈ I.val) :
    ∃ i, pick I i = v :=
  ⟨(order I).symm ⟨v,h⟩,congrArg Subtype.val ((order I).apply_symm_apply ⟨v,h⟩)⟩

noncomputable def assign (I J : Slice V t) : Pair t → V := Sum.elim (pick I) (pick J)

omit [Fintype V] [DecidableEq V] in
theorem assign_iff (I J : Slice V t) :
    Function.Injective (assign I J) ↔ Disjoint I.val J.val := by
  rw [assign,Sum.elim_injective]
  refine ⟨fun h => disjoint_left.mpr ?_,fun h =>
    ⟨pick_inj _,pick_inj _,fun i j => disjoint_iff_ne.mp h _ (pick_mem I i) _ (pick_mem J j)⟩⟩
  intro v hv hw
  obtain ⟨i,hi⟩ := pick_surj hv
  obtain ⟨j,hj⟩ := pick_surj hw
  exact h.2.2 i j (hi.trans hj.symm)

variable (e : Frame V t d)

def Agrees (p : Perm V) (I J : Slice V t) :=
  ∀ i, p (e (inl i)) = assign I J i

noncomputable def weight (K : Type*) [Field K] (I J : Slice V t) (p : Perm V) : K :=
  if Agrees e p I J then signValue K p else 0

theorem fiber (I J : Slice V t) :
    #{p : Perm V | Agrees e p I J} =
      if Disjoint I.val J.val then d.factorial else 0 := by
  by_cases h : Disjoint I.val J.val
  · obtain ⟨b,hb⟩ := complete e _ ((assign_iff _ _).mpr h)
    simp only [h,↓reduceIte]
    convert permutations e b using 2
    ext p
    rw [mem_filter,mem_filter]
    simp only [Agrees,hb]
  have no (p : Perm V) : ¬ Agrees e p I J := by
    intro he
    apply h
    apply (assign_iff _ _).mp
    intro i j eq
    exact Sum.inl_injective (e.injective (p.injective
      ((he i).trans (eq.trans (he j).symm))))
  simp [no,h]

theorem signed :
    linear (weight e K) (signValue K) = (d.factorial : K) • apart K V t := by
  ext I J
  simp only [linear,of_apply,weight,ite_mul,signs_square,zero_mul,Finset.sum_boole,
    fiber,Matrix.smul_apply,apart,smul_eq_mul]
  split <;> simp

end Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
