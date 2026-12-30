import Mettapedia.Combinatorics.WitnessRigidity.WalkMixReserve

/-!
# An arbitrary large subset contains many disjoint repeated blocks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WalkMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {C J : Type} [Fintype C] [Fintype J] {d k : ℕ} {U : Finset (C × J)}

def fiber (U : Finset (C × J)) (i : C) := U.filter fun j => j.1 = i

def heavy (U : Finset (C × J)) (k : ℕ) :=
  univ.filter fun i => k ≤ (fiber U i).card

omit [Fintype C] in
theorem below (U : Finset (C × J)) (i : C) : (fiber U i).card ≤ Fintype.card J := by
  let f (z : ↥(fiber U i)) := z.val.2
  have he : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Prod.ext (((mem_filter.mp x.property).2).trans
      (mem_filter.mp y.property).2.symm) h)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f he

theorem many (hk : k * Fintype.card C ≤ Fintype.card J) (hj : 0 < Fintype.card J)
    (hu : (d+1)*Fintype.card J ≤ U.card) : d ≤ (heavy U k).card := by
  have hh (i : C) : (fiber U i).card ≤
      (if k ≤ (fiber U i).card then Fintype.card J else 0) + k := by
    split
    · exact (below U i).trans (Nat.le_add_right _ _)
    · omega
  have he := sum_le_sum (s := univ) (fun i _ => hh i)
  have hc : U.card = ∑ i, (fiber U i).card :=
    card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => mem_univ _)
  rw [← hc,sum_add_distrib,← sum_filter,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,card_univ,mul_comm (Fintype.card C) k] at he
  change U.card ≤ (heavy U k).card * Fintype.card J + _ at he
  rw [add_mul,one_mul] at hu
  exact Nat.le_of_mul_le_mul_right (by omega) hj

theorem embed (hk : k * Fintype.card C ≤ Fintype.card J) (hj : 0 < Fintype.card J)
    (hu : (d+1)*Fintype.card J ≤ U.card) :
    ∃ (t : Fin d ↪ C) (e : Fin d × Fin k ↪ C × J),
      (∀ i a, (e (i,a)).1 = t i) ∧ ∀ z, e z ∈ U := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card ↥(heavy U k) by
      rw [Fintype.card_fin,Fintype.card_coe];exact many hk hj hu)
  let t : Fin d ↪ C := f.trans (Function.Embedding.subtype _)
  have hh (i : Fin d) : Nonempty (Fin k ↪ ↥(fiber U (t i))) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,Fintype.card_coe]
    exact (mem_filter.mp (f i).property).2
  let g (i) := (hh i).some
  let e (z : Fin d × Fin k) := (g z.1 z.2).val
  have he (i a) : (e (i,a)).1 = t i := (mem_filter.mp (g i a).property).2
  have hi : Function.Injective e := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he'
    obtain rfl : i = j := t.injective ((he i a).symm.trans ((congrArg Prod.fst he').trans (he j b)))
    exact Prod.ext rfl ((g i).injective (Subtype.ext he'))
  exact ⟨t,⟨e,hi⟩,he,fun z => (mem_filter.mp (g z.1 z.2).property).1⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.WalkMix
