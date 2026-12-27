import Mettapedia.Combinatorics.WitnessRigidity.IntegralSectionEncoding

/-!
# Every additive section has the same trace
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
open Finset SignedMarginal
open LocalDistribution (Agrees)
open scoped Classical

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → ℤ}
variable {F : Visible V}

noncomputable section

variable {P Q : Operator V A} {D E : ℤ}

theorem supported_atom (hf : Lower F) (h : F (support d a)) :
    anchored d F (atom a) = atom a := by
  apply (fixed_iff hf _ _).mpr
  intro b hb
  exact ite_eq_right (show b ≠ a from fun he => hb (he.symm ▸ h))

theorem diagonal (hf : Lower F) (d a : V → A) :
    anchored d F (atom a) a = if F (support d a) then 1 else 0 := by
  split
  · next h => simp [supported_atom hf h,atom]
  · next h => exact sparse hf d (observe (atom a)) a h

def trace (P : Operator V A) := ∑ a, P (atom a) a

theorem anchored_trace (hf : Lower F) (d : V → A) :
    trace (anchored d F) = width F (Fintype.card A) := by
  unfold trace
  simp_rw [diagonal hf]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← index_count F d]
  exact congrArg Nat.cast (Fintype.card_subtype (fun a => F (support d a))).symm

theorem interchange (P Q : Operator V A) :
    (∑ a, P (Q (atom a)) a) = ∑ a, Q (P (atom a)) a := by
  simp_rw [linear P (Q _),linear Q (P _)]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem Scaled.traces (hp : Scaled F D P) (hq : Scaled F E Q) :
    E * trace P = D * trace Q := by
  have he := interchange P Q
  simp only [hp.comp hq,hq.comp hp,Pi.smul_apply] at he
  simpa [trace,mul_sum] using he

theorem Scaled.trace_eq (hp : Scaled F D P) (hf : Lower F) (d : V → A) :
    trace P = D * width F (Fintype.card A) := by
  simpa only [one_mul,anchored_trace hf d] using hp.traces (scaled_anchored hf d)

def deficit (D : ℤ) (P : Operator V A) (a : V → A) := D - P (atom a) a

theorem Scaled.sum_deficit (hp : Scaled F D P) (hf : Lower F) (d : V → A) :
    ∑ a, deficit D P a =
      D * ((Fintype.card A : ℤ) ^ Fintype.card V - width F (Fintype.card A)) := by
  unfold deficit
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,
    Nat.cast_pow,mul_comm _ D,mul_sub,← hp.trace_eq hf d]
  rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
