import Mettapedia.Combinatorics.WitnessRigidity.IntegralSectionLower

/-!
# Upper certificates from integer mixtures of anchors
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

theorem anchored_cost (a d : V → A) :
    variation (anchored d (boundary univ) (atom a)) =
      1 + slope (Fintype.card V) * (if Opposite d a then 1 else 0) := by
  by_cases h : Opposite d a
  · change variation (project d _ _) = _
    rw [sharp h,boundary_price,card_univ,ite_eq_left h,mul_one,slope]
    omega
  · rw [supported_atom (lower_boundary _) (visible_iff.mpr h),single,
      ite_eq_right h,mul_zero,add_zero]

variable (m : (V → A) → ℕ)

def total (m : (V → A) → ℕ) : ℤ := ∑ d, (m d : ℤ)

def loadAt (m : (V → A) → ℕ) (a : V → A) : ℤ :=
  ∑ d, (m d : ℤ) * (if Opposite d a then 1 else 0)

def mix (m : (V → A) → ℕ) : Operator V A :=
  AddMonoidHom.mk' (fun w => ∑ d, m d • (anchored d (boundary univ) w))
    (fun u v => by simp only [map_add,smul_add,sum_add_distrib])

theorem mix_apply (w : Law V A) :
    mix m w = ∑ d, m d • (anchored d (boundary univ) w) := rfl

theorem observe_mix (w : Law V A) (s : Finset V) (a : V → A) :
    observe (mix m w) s a = ∑ d, (m d : ℤ) *
      observe (anchored d (boundary univ) w) s a := by
  simp only [observe,mix_apply,
    Finset.sum_apply,Pi.smul_apply,mul_sum]
  simp only [nsmul_eq_mul]
  exact sum_comm

theorem mix_scaled : Scaled (boundary univ) (total m) (mix m) := by
  constructor
  · intro w s hs a
    rw [observe_mix,total,sum_mul]
    apply sum_congr rfl
    intro d _
    rw [(scaled_anchored (lower_boundary _) d).recover _ s hs a,one_mul]
  · intro u v h
    simp only [mix_apply]
    apply sum_congr rfl
    intro d _
    rw [(scaled_anchored (lower_boundary _) d).forget u v h]

theorem mix_deficit (a : V → A) :
    deficit (total m) (mix m) a = loadAt m a := by
  unfold deficit total loadAt
  simp only [mix_apply,Finset.sum_apply,Pi.smul_apply,← sum_sub_distrib]
  simp only [nsmul_eq_mul]
  apply sum_congr rfl
  intro d _
  rw [← deficit_anchored d a,deficit,mul_sub,mul_one]

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
