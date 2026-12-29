import Mettapedia.Combinatorics.WitnessRigidity.IsolationBarrier

/-!
# Necessary leading term in the arity for exact incidence decoding
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection LabelCover
open scoped Classical

noncomputable section

variable {I Y K L : Type*} {G : I → I → Prop} {side : I → Bool}
variable {F : K → Finset Y} {T : I → Finset L} {d : Y}

def discardSize (B d : ℕ) := B^d / 2

abbrev Obstruction (n B d : ℕ) := Fin (discardSize B d) ⊕ Menu n B

theorem obstruction_size {n B d : ℕ} (hd : 2 ≤ d) (hb : 32*(n+2) ≤ B) :
    Fintype.card (Obstruction n B d) ≤ B^d := by
  have he : B^2 ≤ B^d := Nat.pow_le_pow_right (by omega) hd
  have hs : B+1 ≤ 2*B := by omega
  have hh : 2*((n+2)*(8*(B+1))) ≤ B^2 := by
    nlinarith only [Nat.mul_le_mul hb hs]
  unfold Obstruction Menu discardSize
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  omega

theorem obstruction_room {v n B d : ℕ} (hd : 2 ≤ d) (hb : 32*(n+2) ≤ B)
    (hv : v ≤ B) (hn : 2^n ≤ v^(d+1)) :
    2^n ≤ discardSize B d * (49*v) := by
  have he : B^2 ≤ B^d := Nat.pow_le_pow_right (by omega) hd
  have ht : 4 ≤ B^2 := (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left (by omega) _)
  have hc : B^d ≤ 49*discardSize B d := by unfold discardSize; omega
  rw [pow_succ] at hn
  exact (hn.trans (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hv d).trans hc))).trans_eq
    (by ring)

/-- For v varying bits and a B-bit description of the input, the
partition can be included in the original polynomial list budget. -/
theorem slope {X : Type*} [Fintype X] {v n B d : ℕ} (hx : Fintype.card X ≤ 2^B)
    (R : X → Bits (Fin n) → Prop) (hd : 2 ≤ d) (hb : 32*(n+2) ≤ B)
    (hv : v ≤ B) (hn : 2^n ≤ v^(d+1)) :
    Fintype.card (Obstruction n B d) ≤ B^d ∧
    ∃ F : Obstruction n B d → Finset (Bits (Fin n)), Valid R F ∧
      ∀ {I L : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool} {T : I → Finset L},
        v ≤ Fintype.card I → Across G side → Rich G → Represents T (Legal G) →
        ∀ (g : Bits (Fin n) → L) (u : Bits (Fin n)), ¬ Extracts T g u G F := by
  have hu := Isolation.universal hx R
  rw [Fintype.card_fin] at hu
  obtain ⟨H,_,hh⟩ := hu
  have hr : Fintype.card (Bits (Fin n)) ≤ Fintype.card (Fin (discardSize B d))*(49*v) := by
    simpa [Bits] using obstruction_room hd hb hv hn
  obtain ⟨F,hf,hg⟩ := mixed_barrier hr hh
  exact ⟨obstruction_size hd hb,F,hf,fun hi ha => hg ha (Nat.mul_le_mul_left _ hi)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
