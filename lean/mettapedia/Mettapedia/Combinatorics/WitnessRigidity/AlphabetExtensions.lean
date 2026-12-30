import Mettapedia.Combinatorics.WitnessRigidity.AlphabetBoundary

/-!
# A whole family of mixed extensions of one pure input
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Alphabet
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation CrossMass Concentration PromiseDepth Real SkipSparse SkipLoad SkipTrace SelectiveBank
open scoped Classical

noncomputable section

variable {I W K : Type} {Ω : Type*} [Fintype I] [Fintype Ω] {G : I → I → Prop}
variable {R : Bits I → W → Prop} {d : W} {F : K → Finset W} {x : Bits I}
variable {μ : Ω → ℝ} {a : Ω → K} {U : Ω → Finset I} {t : ℝ} {s : ℕ}

variable {f : Ω → Bits I → K} {q : Ω → Bits I → Finset I}
variable {u : ℝ} {y : Bits I}

variable {P : K → Prop} {S V : Finset I}

variable {r : ℕ}

def light (μ : Ω → ℝ) (q : Ω → Bits I → Finset I) (S : Finset I) (r : ℕ) :=
  (univ \ S).filter fun i => 3*r*fee μ q S i < 1

theorem light_count (h : Distribution μ) (q : Ω → Bits I → Finset I)
    (S : Finset I) (r : ℕ) :
    ((univ \ S).card:ℝ) ≤ (light μ q S r).card + 3*r*priceAt μ q (mark S) := by
  let L := light μ q S r
  let D := (univ \ S) \ L
  have he (i) (hi : i ∈ D) : 1 ≤ 3*r*fee μ q S i := by
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
    exact le_of_not_gt fun ht => hj (mem_filter.mpr ⟨hi,ht⟩)
  have hc : D.card+L.card = (univ \ S).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have hs := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hs
  have hl := hs.trans (mul_le_mul_of_nonneg_left (fee_bound h _ _ _) (by positivity))
  rw [← hc,Nat.cast_add,add_comm]
  exact add_le_add_right hl _

theorem Boundary.extensions (h : Boundary R F P μ q S)
    (hv : V.Nonempty) (hl : V ⊆ light μ q S r) (hc : V.card ≤ r) :
    Mixed R F P (mark (S ∪ V)) := by
  refine h.mixed V hv (disjoint_left.mpr fun i hi hu =>
    (mem_sdiff.mp (mem_filter.mp (hl hu)).1).2 hi) ?_
  have he (i) (hi : i ∈ V) : 3*r*fee μ q S i < 1 := (mem_filter.mp (hl hi)).2
  have hs := sum_lt_sum_of_nonempty hv he
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hs
  have hp := hv.card_pos.trans_le hc
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 3*r by positivity)
  linarith only [hs,show (V.card:ℝ) ≤ r by exact_mod_cast hc]

def ambiguous (R : Bits I → W → Prop) (F : K → Finset W) (P : K → Prop) :=
  univ.filter (fun x => Mixed R F P x)

theorem Boundary.count (h : Boundary R F P μ q S) (hr : 0 < r) :
    (light μ q S r).card.choose r ≤ (ambiguous R F P).card := by
  let A := (light μ q S r).powersetCard r
  let f (V : Finset I) := mark (S ∪ V)
  have he (V : Finset I) (hv : V ∈ A) : (univ.filter (fun i => f V i = true)) \ S = V := by
    have hh := (mem_powersetCard.mp hv).1
    ext i
    simp only [f,mem_sdiff,mem_filter,mem_univ,true_and,marked,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun hi =>
      ⟨Or.inr hi,(mem_sdiff.mp (mem_filter.mp (hh hi)).1).2⟩⟩
  have hi : Set.InjOn f A := by
    intro V hv D hd hx
    rw [← he V hv,hx,he D hd]
  rw [← card_powersetCard,← card_image_of_injOn hi]
  apply card_le_card
  intro x hx
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨hv,hc⟩ := mem_powersetCard.mp hv
  exact mem_filter.mpr ⟨mem_univ _,h.extensions (card_pos.mp (by omega)) hv hc.le⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Alphabet
