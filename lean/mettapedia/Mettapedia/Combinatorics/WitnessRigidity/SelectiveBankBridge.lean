import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankUpper
import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankPath

/-!
# The same trace law for the explicit nonadaptive upper construction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation CrossMass Concentration PromiseDepth Real SkipSparse SkipLoad SkipTrace PrefixFormula PrefixFormula.Form ProbeProjection ProbeProjection.Rows WitnessCut
open scoped Classical

noncomputable section

variable {I W K : Type} {Ω : Type*} [Fintype I] [Fintype Ω] {G : I → I → Prop}
variable {R : Bits I → W → Prop} {d : W} {F : K → Finset W} {x : Bits I}
variable {μ : Ω → ℝ} {a : Ω → K} {U : Ω → Finset I} {t : ℝ}

variable {s : ℕ}

def uniformCoin (Ω : Type*) [Fintype Ω] (_ : Ω) : ℝ := (Fintype.card Ω : ℝ)⁻¹

theorem coin_law (ho : 0 < Fintype.card Ω) : Distribution (uniformCoin Ω) := by
  have hh : (Fintype.card Ω:ℝ) ≠ 0 := by positivity
  exact ⟨fun _ => by unfold uniformCoin;positivity,by simp [uniformCoin,hh]⟩

theorem error_rate (ho : 0 < Fintype.card Ω) (P : Ω → Prop) [DecidablePred P]
    (he : 3*(univ.filter P).card ≤ Fintype.card Ω) :
    mean (uniformCoin Ω) (fun ω => hit (P ω)) ≤ 1/3 := by
  have hh : 0 < (Fintype.card Ω:ℝ) := by positivity
  unfold mean uniformCoin
  rw [← mul_sum]
  have ha : ∑ ω, hit (P ω) = ((univ.filter P).card:ℝ) := by
    rw [← sum_boole]
    exact sum_congr rfl fun _ _ => by simp [hit]
  rw [ha,inv_mul_le_iff₀ hh]
  linarith only [show 3*((univ.filter P).card:ℝ) ≤ Fintype.card Ω by exact_mod_cast he]

variable {Y Z : Type} [Fintype Y] [Fintype Z] {m r n : ℕ} {z : Tag Y ↪ Bits Z}
variable {D : Index (Bits Y) m → Finset (Bits Y)} {y : Bits Y}
variable {q : Scheme Y I} {p : Wiring I (Address n Z)}

theorem Physical.trace (h : Physical G m r z D y q p) :
    ∃ (U : Coins G m r → Finset I) (a : Coins G m r → Index (Bits Y) m),
      TraceLaw (fun x => sat z n (p.bit x)) D (uniformCoin (Coins G m r)) U a
        ((4*threshold r:ℕ):ℝ) := by
  obtain ⟨f,hf,he⟩ := h.select
  have ht (x : Bits I) : mean (uniformCoin (Coins G m r))
      (fun ω => hit (¬Success (sat z n (p.bit x)) D (f ω x))) ≤ 1/3 := by
    apply error_rate h.coins (fun ω => ¬Success (sat z n (p.bit x)) D (f ω x))
    exact (Nat.mul_le_mul_right _ (by decide : 3 ≤ 4)).trans (he x)
  obtain ⟨U,hu⟩ := TraceLaw.of_batch (R := fun x => sat z n (p.bit x))
    (coin_law h.coins) hf ht
  exact ⟨_,_,hu⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
