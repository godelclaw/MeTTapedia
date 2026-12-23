import Mettapedia.Combinatorics.WitnessRigidity.LayerTransportCut

/-!
# The exact maximum at every shorter geometric sample budget
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw
open scoped Classical


variable {n : ℕ}

theorem denom_strict : StrictMono denom := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold denom
  have hn : 0 < 2^(k+1) := by positivity
  rw [pow_succ 2 (k+1)]
  omega

theorem cut_lower (i : Fin n) :
    2 - unit i ≤ saving (tariff n) (piece i false) (piece i true) := by
  have hp : Law (piece i false) := tail_law i.isLt _
  have hq : Law (piece i true) := tail_law i.isLt _
  have ha : UniqueHit (read n) (read n) (piece i false) (piece i true) :=
    hit_iff.mpr (tail_apart _ _)
  have he : Flat (piece i false) (piece i true) := tail_flat _ _
  have h₀ : value (piece i false) (piece i true) (tariff n 0) = 0 :=
    (value_zero hp hq).mpr (two_shifts.mpr he).1
  have h₁ : value (piece i false) (piece i true) (tariff n 1) = 0 :=
    (value_zero hp hq).mpr (two_shifts.mpr he).2
  have h₂ : value (piece i false) (piece i true) (tariff n 2) ≤ unit i := cut_price i
  obtain ⟨π,hπ,hh⟩ := attained hp hq (price (tariff n))
  have hl : (Fintype.card (Fin 3) : ℝ)-1 ≤ cost π (price (tariff n)) := cost_lower hp hπ ha.lower
  norm_num at hl
  rw [saving_formula,Fin.sum_univ_three,h₀,h₁,← hh]
  linarith

theorem cut_exact (i : Fin n) :
    saving (tariff n) (piece i false) (piece i true) = 2 - unit i := by
  have hk : n - (i.val+1) < n := by omega
  have hh := sample_upper (tail_law i.isLt false) (tail_law i.isLt true)
    (tail_counts _ _ _) (tail_counts _ _ _) (denom_pos _) le_rfl (denom_strict hk)
  rw [one_div] at hh
  exact le_antisymm hh (cut_lower i)

theorem best_shorter {k : ℕ} (hk : k < n) :
    (∃ p q, Law p ∧ Law q ∧ Counts (denom k) p ∧ Counts (denom k) q ∧
      saving (tariff n) p q = 2 - 1 / denom k) ∧
    ∀ m, 0 < m → m ≤ denom k → ∀ p q, Law p → Law q → Counts m p → Counts m q →
      saving (tariff n) p q ≤ 2 - 1 / denom k := by
  let i : Fin n := ⟨n-k-1,by omega⟩
  have he : n - (i.val+1) = k := by dsimp [i]; omega
  constructor
  · rw [← he,one_div]
    exact ⟨piece i false,piece i true,tail_law i.isLt _,tail_law i.isLt _,tail_counts _ _ _,
      tail_counts _ _ _,cut_exact i⟩
  exact fun _ hm hl _ _ hp hq hc hd => sample_upper hp hq hc hd hm hl (denom_strict hk)

end Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
