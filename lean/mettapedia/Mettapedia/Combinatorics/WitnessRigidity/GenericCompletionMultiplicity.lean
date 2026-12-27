import Mettapedia.Combinatorics.WitnessRigidity.GenericCompletionBases

/-!
# Multiplicity of a column basis under generic completion
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GenericCompletion
open Finset Matrix MvPolynomial PrimitiveRows WideMinors
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable {s x : Finset (Fin r)}

abbrev Match (s x : Finset (Fin r)) :=
  ↥(sᶜ : Finset (Fin r)) ≃ ↥(xᶜ : Finset (Fin r))

def fill (e : Match s x) : Places s where
  toFun i := (e i).val
  inj' _ _ eq := e.injective (Subtype.ext eq)

theorem vacant_fill (e : Match s x) : vacant (fill e) = x := by
  ext k
  rw [mem_vacant]
  constructor
  · intro neq
    by_contra out
    obtain ⟨i,hi⟩ := e.surjective ⟨k,mem_compl.mpr out⟩
    exact neq i (congrArg Subtype.val hi)
  rintro hx i rfl
  exact mem_compl.mp (e i).property hx

theorem fiber (card : x.card = s.card) :
    (univ.filter fun u : Places s => vacant u = x).card = (r - s.card).factorial := by
  have eq : Fintype.card ↥(sᶜ : Finset (Fin r)) = Fintype.card ↥(xᶜ : Finset (Fin r)) := by
    rw [Fintype.card_coe,Fintype.card_coe,card_compl,card_compl,card]
  have n : (univ : Finset (Match s x)).card = (r - s.card).factorial := by
    rw [card_univ,Fintype.card_equiv (Fintype.equivOfCardEq eq),Fintype.card_coe,
      card_compl,Fintype.card_fin]
  rw [← n]
  symm
  apply Finset.card_bij (fun e _ => fill e)
  · exact fun e _ => mem_filter.mpr ⟨mem_univ _,vacant_fill e⟩
  · intro e _ e' _ h
    exact Equiv.ext (fun i => Subtype.ext (congrArg (fun u : Places s => u i) h))
  intro u hu
  have mem (i) : u i ∈ xᶜ := by
    rw [← (mem_filter.mp hu).2,vacant,compl_compl]
    exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  let f := fun i => (⟨u i,mem i⟩ : ↥(xᶜ : Finset (Fin r)))
  have inj : Function.Injective f :=
    fun _ _ h => u.injective (congrArg Subtype.val h)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,eq⟩)
  exact ⟨e,mem_univ _,rfl⟩

theorem collect (s : Finset (Fin r)) (p : Finset (Fin r) → Prop) :
    (univ.filter fun u : Places s => p (vacant u)).card =
      ((univ.powersetCard s.card).filter p).card * (r - s.card).factorial := by
  have maps : Set.MapsTo (@vacant r s)
      (↑(univ.filter fun u : Places s => p (vacant u)) : Set (Places s))
      (↑((univ.powersetCard s.card).filter p) : Set (Finset (Fin r))) :=
    fun u hu => mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,vacant_card u⟩,(mem_filter.mp hu).2⟩
  rw [card_eq_sum_card_fiberwise maps]
  apply Finset.sum_const_nat
  intro x hx
  obtain ⟨m,px⟩ := mem_filter.mp hx
  rw [← fiber (mem_powersetCard.mp m).2]
  congr 1
  ext u
  simp only [mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
  exact fun eq => eq.symm ▸ px

end Mettapedia.Combinatorics.WitnessRigidity.GenericCompletion
