import Mettapedia.Combinatorics.WitnessRigidity.PrimeTableColumns
import Mettapedia.Combinatorics.WitnessRigidity.PrimeTableMachines

/-!
# Two copies and a single lookup for the explicit column family
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
open Finset CrossRead AddressMix ResidualMemory SkipProgram ProbeProjection
open scoped Classical

noncomputable section

variable {p : ℕ} {B Z : Type} [Fintype B] [Fintype Z]

theorem nonzero (hq : Fintype.card B < Fintype.card (Vec Z)) :
    ∃ e : B ↪ Vec Z, ∀ i, (encode e).weight i ≠ 0 := by
  let S := (univ : Finset (Vec Z)).erase 0
  have hh : Fintype.card B ≤ Fintype.card ↥S := by
    have hc : S.card + 1 = Fintype.card (Vec Z) := by
      rw [← card_univ]
      exact card_erase_add_one (mem_univ _)
    rw [Fintype.card_coe]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hh
  refine ⟨e.trans (Function.Embedding.subtype _),?_⟩
  rintro (i|j)
  · exact (mem_erase.mp (e i).property).1
  change axis j ≠ 0
  intro he
  have := congrFun he j
  simp [axis] at this

abbrev Y (p : ℕ) := WalkMix.Positions p

variable [Fact p.Prime]

def Window (p q : ℕ) := p * WalkMix.width p - 2*margin p q

theorem family (hp : 3 < p) (hb : Fintype.card B < Fintype.card (Vec Z))
    (hq : Fintype.card (Vec Z) < p)
    (hw : 2*margin p (Fintype.card (Vec Z)) ≤ p * WalkMix.width p) :
    ∃ (M : Machine (Site B Z (Y p) ⊕ B) (States p B Z (Y p)))
      (P : Machine (Site B Z (Y p)) (States p B Z (Y p))),
      Free M ∧ (∀ w l z, Halt M w M.start l z →
        l.Nodup ∧ Wiring.repeats ((double (source B Z (Y p))).trace l) ≤ 1) ∧
      One P ∧ ResidualMemory.project (double (source B Z (Y p))) (Wins M) = Wins P ∧
      ∀ {T : Type} (R : Machine (Site B Z (Y p)) T), Wins R = Wins P →
        ∀ t : Fintype (bank R), (p-1) * p^2 * Window p (Fintype.card (Vec Z)) *
          2^(Fintype.card B + Fintype.card Z) ≤ @Fintype.card (bank R) t * p := by
  obtain ⟨e,he⟩ := nonzero hb
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Vec Z) ≤ Fintype.card (ZMod p) by rw [ZMod.card];omega)
  obtain ⟨M,P,hm,ht,ho,hc,hs⟩ := machines e ι (columns (Vec Z))
  refine ⟨M,P,hm,ht,ho,hs,?_⟩
  intro T R hr t
  rw [← Fintype.card_sum]
  apply PrimeTable.bank_bound (hr.trans hc) (rich hp hq) he
  rw [WalkMix.length,Window]
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
