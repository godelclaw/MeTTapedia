import Mettapedia.Combinatorics.WitnessRigidity.Petersen

/-!
# Four certificates for the price spectrum

Each certificate consists of three integers. Read the digits of each
from the least significant end to obtain the level, row and column of
successive diagonal entries. The proof checks the relation on actual
colourings, independently of any provided adjacency matrix.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Petersen
open Priced Finset

abbrev Tests {W X : Type*} (R : W → X → Prop) {n k : ℕ}
    (p : Fin n → Fin k) (w : Fin n → W) (x : Fin n → X) :=
  (∀ i j, i ≤ j → p i ≤ p j) ∧ (∀ i, R (w i) (x i)) ∧
  ∀ i j, p i ≤ p j → R (w i) (x j) → i = j

theorem certify {W X : Type*} [Fintype W] {R : W → X → Prop} {n k : ℕ}
    (p : Fin n → Fin k) (w : Fin n → W) (x : Fin n → X)
    (h : Tests R p w x) : Blocks R univ n k := by
  refine ⟨p, w, x, fun i j => h.1 i j, ?_, fun _ => mem_univ _, h.2⟩
  intro i j e
  rcases le_total (p i) (p j) with le | le
  · exact h.2.2 i j le (e.symm ▸ h.2.1 j)
  · exact (h.2.2 j i le (e ▸ h.2.1 i)).symm

theorem packed {n k : ℕ} [NeZero k] (p w x : ℕ)
    (h : Tests edge (fun i : Fin n => digit k p i.val)
      (fun i => digit 30 w i.val) (fun i => digit 30 x i.val)) :
    Blocks edge univ n k :=
  certify _ _ _ h

theorem lower12 : Blocks edge univ 12 1 := by
  apply packed 0 364656057252860761 248068289477097348
  decide +kernel

theorem lower18 : Blocks edge univ 18 2 := by
  apply packed 261632 333522446589807813699279485 252793319009461302501721572
  decide +kernel

theorem lower20 : Blocks edge univ 20 3 := by
  apply packed 3486518316 298539088474939721943660580561 14724235881790670408893123848
  decide +kernel

theorem lower21 : Blocks edge univ 21 5 := by
  apply packed 476798705566250 6106573668877240407982584667413 14562320288253539597998193157
  decide +kernel

theorem induced12 : Induced edge univ 12 := one_block_iff.mp lower12

theorem free12 : 12 ≤ freeWidth edge univ := free_iff.mpr induced12

theorem four_levels : Blocks edge univ 20 4 := by
  obtain ⟨c, w, x, mono, h⟩ := lower20
  refine ⟨fun i => (c i).castSucc, w, x, fun i j e => ?_, ?_⟩
  · exact Fin.castSucc_le_castSucc_iff.mpr (mono e)
  · exact h.weaken fun _ _ e => Fin.castSucc_le_castSucc_iff.mp e

theorem triangular21 : Triangular edge univ 21 := lower21.triangular

theorem priced21 : ∃ p : Idx → Fin 5, 21 ≤ width edge (fixed p) univ :=
  blocks_iff.mp lower21

end Mettapedia.Combinatorics.WitnessRigidity.Petersen
