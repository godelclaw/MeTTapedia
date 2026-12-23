import Mettapedia.Combinatorics.WitnessRigidity.LayerTransportLoss

/-!
# Exact full saving or a loss of at least one sample unit
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw
open scoped Classical


variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {m : ℕ} {Z : I → Type*}
variable {f : ∀ i, X → Z i} {g : ∀ i, Y → Z i}

theorem top_gap (hp : Law p) (hq : Law q) (hc : Counts m p) (hd : Counts m q)
    (hk : 1 < Fintype.card I) (hm : 0 < m)
    (h : (Fintype.card I : ℝ)-1-1/m < saving (errors f g) p q) :
    saving (errors f g) p q = (Fintype.card I : ℝ)-1 := by
  have hn : (0:ℝ) < m := by positivity
  have hu (i) : UnitPrice (errors f g i) := unit_miss (f i) (g i)
  have he (i) : Equal p q (f i) (g i) := by
    apply resolved hp hq hc hd hm
    have hh := h.trans_le (lose_private hp hq hu hk i)
    have hl : value p q (errors f g i) < 1 / m := by linarith
    exact (lt_div_iff₀' hn).mp hl
  apply (full_saving hp hq hk).mpr
  refine ⟨he,?_⟩
  intro x y hx hy i j hi hj
  by_contra hne
  obtain ⟨π,hπ,ht,hl⟩ := match_one hp hq (by positivity) (hc.lower hm hx) (hd.lower hm hy)
    (he i) hi
  exact h.not_ge (lose_common hp hq hu (i := i) (j := j) (Ne.symm hne) hπ ht
    ((missed_entry hp hπ hj).trans (sub_le_sub_left hl _)))

theorem precision_upper {n : ℕ} {p q : World n → ℝ} (hp : Law p) (hq : Law q)
    (hc : Counts m p) (hd : Counts m q) (hm : 0 < m) (h : ¬ denom n ∣ m) :
    saving (tariff n) p q ≤ 2 - 1/m := by
  by_contra! hh
  have he : (Fintype.card (Fin 3) : ℝ) - 1 = 2 := by norm_num
  rw [← he] at hh
  have hf := top_gap (f := read n) (g := read n) hp hq hc hd (by simp) hm hh
  exact h (necessary hp hq (hf.trans he) hc)

theorem sample_upper {n M : ℕ} {p q : World n → ℝ} (hp : Law p) (hq : Law q)
    (hc : Counts m p) (hd : Counts m q) (hm : 0 < m) (he : m ≤ M) (h : M < denom n) :
    saving (tariff n) p q ≤ 2 - 1/M := by
  have hn : ¬ denom n ∣ m := fun ha => (he.trans_lt h).not_ge (Nat.le_of_dvd hm ha)
  exact (precision_upper hp hq hc hd hm hn).trans (sub_le_sub_left
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast he)) _)

end Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
