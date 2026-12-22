import Mettapedia.Combinatorics.WitnessRigidity.RadoReserve

/-!
# A rank criterion for simultaneously assigning items under quotas
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Rado
open scoped Classical
open Finset Module
variable {I J : Type*} {K : Type*} [Field K] {V : J → Type*}
  [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
  [∀ j, FiniteDimensional K (V j)] [Fintype J]

variable [Fintype I] [DecidableEq J] {A : ∀ j, I → Set (V j)}
  {q : J → ℕ} {c : I → J}

def Fits (K : Type*) [Field K] [∀ j, Module K (V j)]
    (A : ∀ j, I → Set (V j)) (q : J → ℕ) :=
  ∃ c : I → J, Assign K A c ∧ ∀ j, Fintype.card (Fiber c j) ≤ q j

omit [Fintype I] [DecidableEq J] [Fintype J] [∀ j, FiniteDimensional K (V j)] in
theorem Assign.pull {X : Type*} (a : Assign K A c) (u : X → I) (inj : Function.Injective u) :
    Assign K (fun j i => A j (u i)) (c ∘ u) := by
  intro j
  obtain ⟨f,t,h⟩ := a j
  let v : Fiber (c ∘ u) j → Fiber c j := fun i => ⟨u i.val,i.property⟩
  have iv : Function.Injective v := fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  exact ⟨f ∘ v,fun i => t (v i),h.comp v iv⟩

theorem sufficient (h : ∀ s, #s ≤ ∑ j, min (q j) (size K (A j) s)) : Fits K A q := by
  let b := fun j => finrank K (V j) - q j
  obtain ⟨z,a⟩ := reserve_assign h (b := b) (fun _ => rfl)
  let c := z ∘ Sum.inl
  refine ⟨c,a.pull Sum.inl Sum.inl_injective,fun j => ?_⟩
  have forced (x : Fin (b j)) : z (.inr ⟨j,x⟩) = j := by
    let i : I ⊕ Extras b := .inr ⟨j,x⟩
    obtain ⟨f,t,_⟩ := a (z i)
    exact Eq.symm (show j = z i from t ⟨i,rfl⟩)
  let l : Fiber c j → Fiber z j := fun i => ⟨.inl i.val,i.property⟩
  let r : Fin (b j) → Fiber z j := fun x => ⟨.inr ⟨j,x⟩,forced x⟩
  have inj : Function.Injective (Sum.elim l r) := by
    rw [Sum.elim_injective]
    refine ⟨fun _ _ e => Subtype.ext (Sum.inl.inj (congrArg Subtype.val e)),?_,?_⟩
    · intro x y e
      exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj (congrArg Subtype.val e))).2
    · intro i x e
      cases congrArg Subtype.val e
  obtain ⟨_,_,u⟩ := a j
  have le := (Fintype.card_le_of_injective _ inj).trans u.fintype_card_le_finrank
  rw [Fintype.card_sum,Fintype.card_fin] at le
  unfold b at le
  omega

theorem fits_iff :
    Fits K A q ↔ ∀ s, #s ≤ ∑ j, min (q j) (size K (A j) s) := by
  refine ⟨?_,sufficient⟩
  rintro ⟨c,a,u⟩ s
  rw [card_eq_sum_card_fiberwise
    (show Set.MapsTo c (↑s : Set I) (↑(univ : Finset J)) from fun _ _ => mem_univ _)]
  apply sum_le_sum
  intro j _
  let T := s.filter (fun i => c i = j)
  let v : T → Fiber c j := fun i => ⟨i.val,(mem_filter.mp i.property).2⟩
  have iv : Function.Injective v := fun _ _ e => Subtype.ext (congrArg (fun x : Fiber c j => x.val) e)
  have le := Fintype.card_le_of_injective v iv
  rw [Fintype.card_coe] at le
  refine le_min (le.trans (u j)) ?_
  obtain ⟨f,t,k⟩ := a j
  have r := linearIndependent_iff_card_le_finrank_span.mp (k.comp _ iv)
  rw [Fintype.card_coe] at r
  exact r.trans (Submodule.finrank_mono (Submodule.span_le.mpr (by
    rintro w ⟨i,rfl⟩
    exact hull_mem K (mem_filter.mp i.property).1 (t (v i)))))

end Mettapedia.Combinatorics.WitnessRigidity.Rado
