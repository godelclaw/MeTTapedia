import Mettapedia.Combinatorics.WitnessRigidity.CrossMassAffinity

/-!
# A cubic inequality with a uniform price or varying local costs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossMass
open Finset
open scoped Classical

variable {A B : Type*}

noncomputable section

variable [Fintype A] [Fintype B]
variable {M : A → B → ℝ} {E : A → B → Prop}
variable {P : A → B → ℝ} {μ : A → ℝ} {ν : B → ℝ} {q : A → B → ℝ}

theorem Law.nonneg (h : Law E P) : 0 ≤ mass P :=
  sum_nonneg fun a _ => sum_nonneg fun b _ => h.pos a b

def Bounded (E : A → B → Prop) (P : A → B → ℝ) (L : ℝ) :=
  ∀ a b, P a b ≠ 0 → partner E P a b ≤ L

theorem Law.bound {L : ℝ} (h : Law E P) (hs : Bounded E P L) :
    crossing E P ≤ mass P * L := by
  simp only [crossing,mass,sum_mul]
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b _
  by_cases hn : P a b = 0
  · simp [hn]
  exact mul_le_mul_of_nonneg_left (hs a b hn) (h.pos a b)

theorem Law.cube {C L : ℝ} (h : Law E P) (hu : Distribution μ) (hv : Distribution ν)
    (hc : 0 < C) (hL : 0 ≤ L)
    (hh : ∀ a b, P a b ≤ C * (μ a * ν b)) (hs : Bounded E P L) :
    mass P ^ 3 ≤ C ^ 2 * L := by
  let c := (Real.sqrt C)⁻¹
  have he : Priced P μ ν (fun _ _ => c) := by
    intro a b
    change c ^ 2 * P a b ≤ _
    rw [show c ^ 2 = C⁻¹ by unfold c; rw [inv_pow,Real.sq_sqrt hc.le]]
    exact (inv_mul_le_iff₀ hc).mpr (hh a b)
  have hn : 0 ≤ c := by unfold c; positivity
  have hb := (h.priced hu hv (fun _ _ => hn) he).trans (h.bound hs)
  have hav : average P (fun _ _ => c) = c * mass P := by
    simp only [average,mass,mul_sum]
  have hw : c ^ 4 = (C ^ 2)⁻¹ := by
    unfold c
    rw [show (4 : ℕ) = 2 * 2 by decide,pow_mul,inv_pow,Real.sq_sqrt hc.le,inv_pow]
  rw [hav,mul_pow,hw,inv_mul_le_iff₀ (by positivity : 0 < C ^ 2)] at hb
  rcases h.nonneg.eq_or_lt with hz|hp
  · rw [← hz,zero_pow (by decide : 3 ≠ 0)]
    positivity
  apply le_of_mul_le_mul_right _ hp
  exact le_trans (le_of_eq (by ring) : mass P ^ 3 * mass P ≤ mass P ^ 4)
    (hb.trans_eq (by ring))

theorem Law.relative {C r : ℝ} (h : Law E P) (hu : Distribution μ) (hv : Distribution ν)
    (hc : 0 < C) (hr : 0 ≤ r)
    (hh : ∀ a b, P a b ≤ C * (μ a * ν b))
    (hs : Bounded E P (r * mass P)) :
    mass P ^ 2 ≤ C ^ 2 * r := by
  have hb := h.cube hu hv hc (mul_nonneg hr h.nonneg) hh hs
  rcases h.nonneg.eq_or_lt with hz|hp
  · rw [← hz,zero_pow (by decide : 2 ≠ 0)]
    positivity
  exact le_of_mul_le_mul_right (show mass P ^ 2 * mass P ≤ C ^ 2 * r * mass P by
    rw [← pow_succ,mul_assoc (C ^ 2)]
    exact hb) hp

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossMass
