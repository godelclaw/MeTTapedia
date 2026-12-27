import Mettapedia.Combinatorics.WitnessRigidity.SharpPairsEquivalence

/-!
# A Boolean criterion for all widths up to twice the rank minus the fixed dimension
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SharpPairs
open Finset Matrix MvPolynomial PrimitiveRows WideMinors GenericCompletion LaminarMinors AssignmentTrace TightWeights
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

open DisjointCosets

variable [Fintype J] {j l : Fin r → J}

theorem intersection (enough : Fintype.card J + a ≤ 2*r) (inj : Function.Injective j)
    (hl : Function.Injective l) :
    ∃ c d : Fin a → Fin r, Function.Injective c ∧ Function.Injective d ∧ l ∘ c = j ∘ d := by
  let s := univ.image j
  let t := univ.image l
  have sj : s.card = r := by simp [s,card_image_of_injective _ inj]
  have tl : t.card = r := by simp [t,card_image_of_injective _ hl]
  have le : a ≤ (s ∩ t).card := by
    have eq := card_union_add_card_inter s t
    have := card_le_univ (s ∪ t)
    omega
  obtain ⟨x,sub,card⟩ := exists_subset_card_eq le
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe x).trans card)).symm
  let k := fun i : Fin a => (e i).val
  have hk : Function.Injective k := fun _ _ h => e.injective (Subtype.ext h)
  have incl : Set.range k ⊆ Set.range j ∩ Set.range l := by
    rintro _ ⟨i,rfl⟩
    have mem := mem_inter.mp (sub (e i).property)
    exact ⟨by simpa [s] using mem.1,by simpa [t] using mem.2⟩
  obtain ⟨c,hc⟩ := Set.range_subset_range_iff_exists_comp.mp (incl.trans Set.inter_subset_right)
  obtain ⟨d,hd⟩ := Set.range_subset_range_iff_exists_comp.mp (incl.trans Set.inter_subset_left)
  exact ⟨c,d,(show Function.Injective (l ∘ c) by rwa [← hc]).of_comp,
    (show Function.Injective (j ∘ d) by rwa [← hd]).of_comp,hc.symm.trans hd⟩

variable [Field K]

omit [Fintype J] in
theorem cube (pos : 0 < a) (test : ArrayTest K a j) : Cube K a r := by
  obtain ⟨_,_,B,one,bits,all,_⟩ := test
  obtain ⟨i,hi⟩ := one pos
  refine ⟨B.submatrix id j,⟨i,?_⟩,fun k l => bits k (j l),all⟩
  funext k
  simp [hi]

theorem duplicate (enough : Fintype.card J + a ≤ 2*r) (inj : Function.Injective j)
    (pos : 0 < a) (test : Cube K a r) : ArrayTest K a j := by
  have room : a ≤ r := by
    have := Fintype.card_le_of_injective j inj
    rw [Fintype.card_fin] at this
    omega
  have : Nonempty (Fin r) := ⟨⟨0,pos.trans_le room⟩⟩
  let f := Function.invFun j
  have left : Function.LeftInverse f j := Function.leftInverse_invFun inj
  obtain ⟨B,⟨i,hi⟩,bits,all⟩ := test
  refine ⟨room,inj,B.submatrix id f,fun _ => ⟨i,?_⟩,fun k l => bits k (f l),?_,?_⟩
  · funext k; simp [hi]
  · intro c hc
    exact all (f ∘ j ∘ c) (by rwa [← Function.comp_assoc,left.id,Function.id_comp])
  intro l hl
  obtain ⟨c,d,hc,hd,eq⟩ := intersection enough inj hl
  refine ⟨c,hc,?_⟩
  rw [eq]
  exact all (f ∘ j ∘ d) (by rwa [← Function.comp_assoc,left.id,Function.id_comp])

theorem overlap (wide : r < Fintype.card J) (enough : Fintype.card J + a ≤ 2*r)
    (inj : Function.Injective j) (pos : 0 < a) :
    Realized K a j ↔ Cube K a r := by
  rw [equivalence wide]
  exact ⟨cube pos,duplicate enough inj pos⟩

end Mettapedia.Combinatorics.WitnessRigidity.SharpPairs
