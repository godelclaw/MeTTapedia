import Mettapedia.Combinatorics.WitnessRigidity.HybridMarginal

/-!
# A bound on the number of conflicting arcs influenced by one paired coin
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ConflictHybrid
open Finset CrossRead Real Concentration ReadProduct SkipLaw SkipTrace SkipSparse
open scoped Classical BigOperators

noncomputable section

variable {I X J : Type*} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {i j : I} {S : Finset I} {F : Finset (I × I)} {s n r l : ℕ}

variable {E : Finset (Stream I)}

theorem event_depends (hs : ∀ i j, G i j → G j i) {p : I × I} (hp : p ∈ forward G side) :
    Depends (nb G p.2) (fun x => hit (event G side p x)) := by
  intro x z hh
  have he := hh p.1 (mem_nb.mpr (hs _ _ (mem_forward.mp hp).1))
  apply congrArg hit
  apply propext
  rw [event_iff hp,event_iff hp,he]
  refine and_congr_right (fun _ => ?_)
  unfold clear
  exact forall_congr' (fun i => forall_congr' (fun hi => by dsimp only;rw [hh i hi]))

def inputs (G : I → I → Prop) (F : Finset (I × I)) (p : ↥F) := nb G p.val.2

theorem event_reads (hs : ∀ i j, G i j → G j i) (hd : ∀ i, (nb G i).card ≤ 100)
    (hf : F ⊆ forward G side) (i : I) :
    (ReadProduct.touches (inputs G F) i).card ≤ 10000 := by
  have he : countTo G (nb G i) univ ≤ 10000 :=
    (cap hd _ _).trans (Nat.mul_le_mul_left 100 (hd i))
  refine le_trans ?_ he
  apply card_le_card_of_injOn (fun p : ↥F => p.val.swap) _
    (Prod.swap_injective.comp Subtype.val_injective).injOn
  intro p hp
  have hi : G p.val.2 i := mem_nb.mp (mem_filter.mp hp).2
  exact mem_between.mpr ⟨hs _ _ (mem_forward.mp (hf p.property)).1,
    mem_nb.mpr (hs _ _ hi),mem_univ _⟩

def conflicts (F : Finset (I × I)) (x z : Bits I) :=
  ∑ p : ↥F, hit (clash p.val x z)

def paired (G : I → I → Prop) (side : I → Bool) (F : Finset (I × I))
    (E : Finset (Stream I)) :=
  𝔼 x : ↥E, 𝔼 z : ↥E, conflicts F (sample G side x.val) (sample G side z.val)

theorem sparse_record (hs : ∀ i j, G i j → G j i) (hd : ∀ i, (nb G i).card ≤ 100)
    (hf : F ⊆ forward G side) (hc : 4898 * Fintype.card I ≤ 100 * F.card)
    (he : E.Nonempty) (hl : Fintype.card (Stream I) ≤ 2^l * E.card)
    (hp : paired G side F E ≤ 175/1000 * (Fintype.card I : ℝ)) :
    Fintype.card I ≤ 2040000000 * l := by
  have ht := record_bits he hl (by decide : 0 < 10000)
    (event_reads hs hd hf) (p := fun p : ↥F => event G side p.val)
    (fun p => event_depends hs (hf p.property))
  change (𝔼 x, ∑ p : ↥F, hit (event G side p.val x)) / 51 ≤
    paired G side F E / 50 + 2 * (↑(10000:ℕ) : ℝ) * l at ht
  have ha := mean_lower hf hd hc
  have he' : (Fintype.card I : ℝ) ≤ 2040000000 * l := by
    norm_num at ht ha
    linarith only [ht,hp,ha]
  exact_mod_cast he'

end

end Mettapedia.Combinatorics.WitnessRigidity.ConflictHybrid
