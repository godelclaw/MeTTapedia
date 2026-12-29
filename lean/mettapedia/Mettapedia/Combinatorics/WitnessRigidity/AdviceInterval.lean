import Mettapedia.Combinatorics.WitnessRigidity.AdviceNecessary

/-!
# A finite interval of less than one doubling for the valid-list threshold
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection ProbeProjection.Rows Isolation LabelCover PrefixFormula PrefixFormula.Scale
open scoped Classical

noncomputable section

variable {I : Type} {Y R K L : Type*} [Fintype I] [Fintype Y] [Fintype R]
variable {s : Finset (Bits I)} {T : I → Finset L} {b k t : ℕ}

variable {n B q : ℕ} {e : Tag (Fin n) ↪ Bits R}

/-- The list may use fewer than k filters. The encoding is chosen afterwards. -/
def EveryValid (s : Finset (Bits I)) (e : Tag (Fin n) ↪ Bits R) (b k : ℕ) :=
  ∀ (K : Type) [Fintype K], Fintype.card K ≤ k →
    ∀ F : K → Finset (Bits (Fin n)), Valid (sat e b) F → DirectedFormula s e b F

theorem enough (hp : Proper s) (hs : 2 ≤ (basis s).card)
    (ht : ∀ i, (rows s i).card ≤ 100) (hv : 0 < Fintype.card I)
    (hb : editSlots (Fintype.card I) n (height (basis s).card) ≤ b)
    (hk : k * (basis s).card ≤ 2 ^ n) : EveryValid s e b k := by
  intro K _ hh F hf
  apply valid_formula hp hs ht hv _ _ hf
  · rw [Fintype.card_fin];exact hb
  · rw [Fintype.card_fin];exact (Nat.mul_le_mul_right _ hh).trans hk

theorem enough_needed (hp : Proper s) (hb : b * (Fintype.card R + 1) ≤ B)
    (h : EveryValid s e b k) :
    (k - validityCost n B) * (basis s).card < 2 ^ n := by
  by_contra! hh
  have hk : validityCost n B ≤ k := by
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le hn.le,zero_mul] at hh
    exact (by positivity : 0 < (2:ℕ)^n).not_ge hh
  obtain ⟨he,F,hf,hu⟩ := guarded_list e hb hk hh
  exact hu hp le_rfl (h _ he.le F hf)

theorem one_doubling (hp : Proper s) (hs : 2 ≤ (basis s).card)
    (ht : ∀ i, (rows s i).card ≤ 100) (hv : 0 < Fintype.card I)
    (hb : editSlots (Fintype.card I) n (height (basis s).card) ≤ b)
    (hB : b * (Fintype.card R + 1) ≤ B) (hc : 2 * validityCost n B ≤ k) :
    (k * (basis s).card ≤ 2^n → EveryValid s e b k) ∧
    (EveryValid s e b k → k * (basis s).card < 2^(n+1)) := by
  refine ⟨enough hp hs ht hv hb,fun h => ?_⟩
  have hn := enough_needed hp hB h
  have hm := Nat.mul_le_mul_right (basis s).card (show k ≤ 2*(k-validityCost n B) by omega)
  rw [pow_succ]
  rw [mul_assoc] at hm
  omega

theorem quadratic_room (hn : 32*(n+2) ≤ B) {d : ℕ} (hd : 2 ≤ d) :
    2 * validityCost n B ≤ B^d := by
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < B) hd)
  have he : B+1 ≤ 2*B := by omega
  unfold validityCost
  nlinarith only [Nat.mul_le_mul hn he]

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
