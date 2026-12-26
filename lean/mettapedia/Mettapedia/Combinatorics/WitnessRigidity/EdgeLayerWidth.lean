import Mettapedia.Combinatorics.WitnessRigidity.EdgeLayerPadding
import Mettapedia.Combinatorics.WitnessRigidity.EdgeLayerTriple

/-!
# Width of arrays modulo row and column effects

The lower bounds here demand global distinctness. The upper bounds
also apply under the weaker row and column distinctness condition.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeLayer
open Equiv Equiv.Perm Finset

def Realized (k n w : ℕ) : Prop :=
  ∃ P : Fin k → Fin w → Perm (Fin n),
    Function.Injective (Function.uncurry P) ∧ OneLayer (layers P)

variable {A J : Type*} [DecidableEq A] [Fintype A] [Fintype J] {k n w : ℕ}

theorem reindex (P : Fin k → J → Perm A)
    (inj : Function.Injective (Function.uncurry P)) (low : OneLayer (layers P))
    (ha : Fintype.card A = n) (hj : w ≤ Fintype.card J) : Realized k n w := by
  let e := Fintype.equivFinOfCardEq ha
  let u : Fin w → J := fun j => (Fintype.equivFin J).symm (Fin.castLE hj j)
  have iu : Function.Injective u :=
    (Fintype.equivFin J).symm.injective.comp (Fin.castLE_injective hj)
  refine ⟨fun i j => e.permCongr (P i (u j)), ?_, ?_⟩
  · rintro ⟨i,j⟩ ⟨r,l⟩ eq
    change e.permCongr (P i (u j)) = e.permCongr (P r (u l)) at eq
    have same : (i,u j) = (r,u l) := inj (e.permCongr.injective eq)
    have both := Prod.mk.inj same
    exact Prod.ext both.1 (iu both.2)
  · obtain ⟨a,b,t,d,eq⟩ := low
    let back (x : Fin n × Fin n) : A × A := (e.symm x.1, e.symm x.2)
    refine ⟨fun i => a i ∘ back, fun j => b (u j) ∘ back, fun i j => t i (u j),
      d ∘ back, ?_⟩
    intro i j x
    simp only [Function.comp_apply, ← eq]
    unfold layers edge back
    rw [Equiv.permCongr_apply]
    split_ifs with h h' h'
    · rfl
    · exact (h' (e.eq_symm_apply.mpr h)).elim
    · exact (h (e.eq_symm_apply.mp h')).elim
    · rfl

theorem Seed.width {P : Fin k → J → Perm A} {s : Finset A} (h : Seed P s)
    (r : Fin k) (ha : Fintype.card A ≤ n)
    (hj : w ≤ Fintype.card J * (n - #s).factorial) : Realized k n w := by
  let T := Fin (n - Fintype.card A)
  have big := h.enlarge T
  have card : Fintype.card (A ⊕ T) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Nat.add_sub_of_le ha]
  refine reindex _ big.unique (big.padded r) card ?_
  rw [Fintype.card_prod, copies_card, card, card_image_of_injective _ Sum.inl_injective]
  exact hj

omit [DecidableEq A] [Fintype A] [Fintype J] in
theorem separate_of_injective {P : Fin k → J → Perm A}
    (inj : Function.Injective (Function.uncurry P)) : Separate P := by
  constructor
  · exact fun i _ _ e => congrArg Prod.snd (inj (a₁ := (i,_)) (a₂ := (i,_)) e)
  · exact fun j _ _ e => congrArg Prod.fst (inj (a₁ := (_,j)) (a₂ := (_,j)) e)

theorem Realized.two (h : Realized 2 n w) : w ≤ 2 * (n-2).factorial := by
  obtain ⟨P,inj,low⟩ := h
  simpa using (separate_of_injective inj).bound low (i := 0) (k := 1) (by decide)

theorem Realized.three (h : Realized 3 n w) (large : 4 ≤ n) :
    w ≤ 3 * (n-3).factorial := by
  obtain ⟨P,inj,low⟩ := h
  simpa using (separate_of_injective inj).three low (by simpa using large)
    (i := 0) (k := 1) (l := 2) (by decide) (by decide) (by decide)

end Mettapedia.Combinatorics.WitnessRigidity.EdgeLayer
