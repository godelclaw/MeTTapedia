import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderWidth

/-!
# An asymmetric coprime rectangle theorem with arbitrary column subsets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Arithmetic

open Completion

variable {H L t l z x y u w : ℕ}

namespace Spectrum

variable {k s m M : ℕ}

namespace Bound

variable {P : ℕ → ℕ} {Y : ℕ}

namespace Sieve

variable {S : Finset ℕ} {r p A B D W : ℕ}

theorem avoid {T : Finset ℕ} (ha : width r ≤ A) (ha' : A ≤ 2^D) (hb : Y ≤ B)
    (hr : m+1 ≤ r) (hy : Y ≤ 2^m) (ht : T ⊆ Ioc (B-Y) B) (hc : 6*Y + r*D < r*T.card) :
    ∃ i ∈ rows r A, ∃ j ∈ T, i.Coprime j := by
  by_contra! h
  have hh := (card_le_card (cover ht h)).trans (card_union_le _ _)
  rw [card_product] at hh
  have hs : rows r A ⊆ Ioc (A-width r) A := filter_subset _ _
  have he := block_le ha' hb hs
  have hm := medium_count ha hb hr hy
  have hp := (counts (by omega : 0 < r) ha).1
  change (rows r A).card * T.card ≤ (rectangles (rows r A) B Y r).card + (block (rows r A) B Y).card at hh
  linarith [Nat.mul_le_mul_left r hh,Nat.mul_le_mul_left r he,
    Nat.mul_lt_mul_of_pos_right hc hp]

def available (H Y : ℕ) := Y.primesLE \ H.primeFactors
def columns (B H Y : ℕ) := (available H Y).image (fun z => B+1-z)

theorem mem_available {z : ℕ} (hh : 0 < H) :
    z ∈ available H Y ↔ z ≤ Y ∧ z.Prime ∧ ¬ z ∣ H := by
  simp only [available,mem_sdiff,Nat.mem_primesLE,Nat.mem_primeFactors]
  have := hh.ne'
  tauto

theorem columns_inside (hh : 0 < H) (hy : Y ≤ B) :
    columns B H Y ⊆ Ioc (B-Y) B := by
  intro i hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  obtain ⟨hl,hp,_⟩ := (mem_available hh).mp hz
  have := hp.pos
  exact mem_Ioc.mpr ⟨by omega,by omega⟩

theorem columns_large (hh : 0 < H) (hd : H ≤ 2^D) (hy : Y ≤ B) :
    Y.primeCounting ≤ (columns B H Y).card+D := by
  have hz : (columns B H Y).card = (available H Y).card := by
    refine card_image_iff.mpr ?_
    intro i hi j hj he
    have := ((mem_available hh).mp hi).1
    have := ((mem_available hh).mp hj).1
    dsimp at he
    omega
  rw [hz,← Nat.primesLE_card_eq_primeCounting]
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add (le_refl _) (factors hh hd))

end Sieve

end Bound

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
