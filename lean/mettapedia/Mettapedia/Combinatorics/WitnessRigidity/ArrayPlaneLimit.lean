import Mettapedia.Combinatorics.WitnessRigidity.ArrayPlaneEntropy

/-!
# Near-optimal size and logarithmic count simultaneously for each fixed number of directions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
open Finset Nibble Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}

variable {d s m q w u' : ℕ} {α β γ : ℝ}


variable {i j : Fin d} {x y : Pt s} {a b : Line s d}

open Filter Topology

theorem large_palettes (hd : 0 < d) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ᶠ s : ℕ in atTop, ∀ [NeZero s], Good s d →
      (budget d η s:ℝ) ≤ (1+ε)*s ∧
      (1-ε)*s*log s ≤ log (palette d η s).card := by
  have hd' : 0 < (d:ℝ) := by positivity
  obtain ⟨η,hp,hh⟩ := exists_between
    (by positivity : 0 < min 1 (min ε (ε/d)))
  rw [lt_min_iff,lt_min_iff] at hh
  obtain ⟨hq,hε,hdη⟩ := hh
  have hr : 0 < ε-d*η := by
    rw [lt_div_iff₀ hd'] at hdη
    linarith
  obtain ⟨c,hc,h⟩ := many hd hp
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht' := tendsto_log_atTop.comp ht
  refine ⟨η,hp,hq,?_⟩
  filter_upwards [eventually_ge_atTop d,ht.eventually_gt_atTop (1/c),
    ht.eventually_ge_atTop (d/(ε-d*η)),
    ht'.eventually_ge_atTop (penalty d η/(ε-η))] with s hs hb hm ha
  intro _ g
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hd.trans_le hs
  have hb' : 1/(s:ℝ) < c := (div_lt_iff₀ hs').mpr (by
    linarith [(div_lt_iff₀ hc).mp hb])
  have ha' : penalty d η ≤ log s * (ε-η) :=
    (div_le_iff₀ (sub_pos.mpr hε)).mp ha
  constructor
  · linarith [budget_le d s hp.le hq.le,(div_le_iff₀ hr).mp hm]
  apply le_trans _ (g.entropy hd hs hp hq.le h hb')
  linarith [mul_le_mul_of_nonneg_right ha' hs'.le]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayPlane
