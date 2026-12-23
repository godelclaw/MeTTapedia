import Mettapedia.Combinatorics.WitnessRigidity.AtomTransportConcentration

/-!
# The maximum multiplicity matters even with no bound on sample size
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw LayerTransport
open scoped Classical


variable {X : Type*} {n L m : ℕ} {p q : World n → ℝ}

def Capped (m L : ℕ) (u : X → ℝ) :=
  Counts m u ∧ ∀ x, (m:ℝ) * u x ≤ L

theorem pop_cap (n : ℕ) (b : Bool) : Capped (denom n) (2^n) (pop n b) := by
  refine ⟨exact_counts n b,?_⟩
  have hn : (0:ℝ) < denom n := by exact_mod_cast denom_pos n
  rintro ⟨l,c,x⟩
  by_cases h : c = b
  · have he : (2:ℝ)^l.val ≤ 2^n :=
      pow_le_pow_right₀ (by norm_num) (show l.val ≤ n by omega)
    simp [pop,ramp,h]
    field_simp
    exact he
  simp [pop,ramp,h]

theorem cap_full (hp : Law p) (hq : Law q) (hc : Capped m L p) (hm : 0 < m)
    (he : saving (tariff n) p q = 2) : 2^n ≤ L := by
  have hh := Nat.le_of_dvd hm (necessary hp hq he hc.1)
  obtain ⟨b,rfl,_⟩ := (only hp hq).mp he
  have ht := (mul_le_mul_of_nonneg_right (by exact_mod_cast hh : (denom n:ℝ) ≤ m)
    (hp.nn (point n b))).trans (hc.2 _)
  have hn : (0:ℝ) < denom n := by exact_mod_cast denom_pos n
  simp [point,pop,ramp] at ht
  field_simp at ht
  exact_mod_cast ht

theorem cap_loss (hp : Law p) (hq : Law q) (hc : Capped m L p) (hd : Capped m L q)
    (hm : 0 < m) (hl : L < 2^n) :
    1 / (6*L+6 : ℝ) ≤ loss p q := by
  have hn : (0:ℝ) < m := by positivity
  have hh : 1/m ≤ loss p q := by
    by_contra! h
    have he : (Fintype.card (Fin 3) : ℝ)-1 = 2 := by norm_num
    have hu := top_gap (f := read n) (g := read n) hp hq hc.1 hd.1 (by simp) hm
      (by rw [he]; unfold loss at h; unfold tariff at h; linarith)
    exact hl.not_ge (cap_full hp hq hc hm (hu.trans he))
  obtain ⟨b,hb⟩ := peak hp hq
  have ht : max (p (point n b)) (q (point n b)) ≤ L * loss p q := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ L by positivity))
    rw [← mul_div_assoc,mul_one,le_div_iff₀' hn,mul_max_of_nonneg _ _ hn.le]
    exact max_le (hc.2 _) (hd.2 _)
  rw [div_le_iff₀' (by positivity)]
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.AtomTransport
