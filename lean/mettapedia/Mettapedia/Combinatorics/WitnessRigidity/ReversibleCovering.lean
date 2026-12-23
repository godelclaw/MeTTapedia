import Mettapedia.Combinatorics.WitnessRigidity.ReversibleQuantale

/-!
# When every state must admit a marked world

The exact condition on the marked k-sets is a covering design of an
affordable strength. This requirement also yields a counting lower
bound on the number of marked worlds.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection

open scoped Pointwise Classical ENNReal
open Equiv Finset

variable {I A : Type*} [LinearOrder I] [Fintype I] {s : Finset I}
    {letter : A → Perm I} {b r k l : ℕ}

def covers (P : Set (Finset I)) (k l : ℕ) :=
  ∀ D : Finset I, D.card = l → ∃ z ∈ P, z.card = k ∧ D ⊆ z

theorem design_iff (gen : generates letter) (P : Set (Finset I)) :
    meets letter s b r (fun F => 1 ≤ score (marked P) F) (fun _ => True) ↔
      ∃ l : ℕ, 0 < l ∧ l ≤ s.card ∧ s.card < l+b ∧
        (Fintype.card I).choose l ≤ r ∧ covers P s.card l := by
  rw [requirements gen (fun _ _ h e => e.trans (score_mono (marked P) h)) (fun _ _ _ _ => trivial)]
  constructor
  · rintro ⟨B,h,le,hit,pay,_,all⟩
    refine ⟨B.card,card_pos.mpr h,le,hit,pay,fun D e => ?_⟩
    obtain ⟨z,hz,mark⟩ := (marked_iff ..).mp (all D e)
    exact ⟨z,mark,hz⟩
  rintro ⟨l,pos,le,hit,pay,cov⟩
  obtain ⟨B,_,e⟩ := exists_subset_card_eq le
  subst l
  refine ⟨B,card_pos.mp pos,le,hit,pay,trivial,fun D eq => ?_⟩
  obtain ⟨z,mark,hz⟩ := cov D eq
  exact (marked_iff ..).mpr ⟨z,hz,mark⟩

omit [LinearOrder I] in
theorem cover_bound (P : Finset (Finset I)) (cov : covers (↑P : Set (Finset I)) k l)
    (uniform : ∀ z ∈ P, z.card = k) :
    (Fintype.card I).choose l ≤ P.card * k.choose l := by
  have sub : (univ : Finset I).powersetCard l ⊆ P.biUnion (fun z => z.powersetCard l) := by
    intro D hD
    have e := (mem_powersetCard.mp hD).2
    obtain ⟨z,mark,_,hz⟩ := cov D e
    exact mem_biUnion.mpr ⟨z,mark,mem_powersetCard.mpr ⟨hz,e⟩⟩
  have bound := (card_le_card sub).trans card_biUnion_le
  rw [card_powersetCard,card_univ] at bound
  apply bound.trans
  exact le_of_eq (sum_const_nat (fun z hz => by rw [card_powersetCard,uniform z hz]))

theorem consistent_marked (gen : generates letter) (P : Set (Finset I)) (ne : s.Nonempty) :
    meets letter s 1 r (fun F => 1 ≤ score (marked P) F) (fun _ => True) ↔
      (Fintype.card I).choose s.card ≤ r ∧ ∀ z : Finset I, z.card = s.card → z ∈ P := by
  rw [design_iff gen]
  constructor
  · rintro ⟨l,_,le,hit,pay,cov⟩
    have eq : l = s.card := by omega
    subst l
    refine ⟨pay,fun z e => ?_⟩
    obtain ⟨v,hv,card,sub⟩ := cov z e
    rwa [eq_of_subset_of_card_le sub (by omega)]
  · rintro ⟨pay,all⟩
    exact ⟨s.card,card_pos.mpr ne,le_rfl,by omega,pay,fun D e => ⟨D,all D e,e,Subset.rfl⟩⟩

end Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection
