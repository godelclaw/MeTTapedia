import Mettapedia.Computability.PNP.PNPv13JointGauge

/-!
# Which information survives conditioning on a live prefix?
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Joint

open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open scoped Classical
set_option autoImplicit false

attribute [local instance] V13QuantitativeEnsemble.worldFintype
variable {E : V13QuantitativeEnsemble} {θ : E.Parameter} {m t : ℕ} {j : E.TargetCoord θ m t}

open Mettapedia.Combinatorics.WitnessRigidity

variable {b : ℝ} {coherent : Prop}
variable {Y₀ Y₁ : E.Public θ m t} {u v : E.Prefix θ m t} {r : E.Probe θ m t}
variable {S C : E.World θ m t → E.World θ m t → Prop}
variable {J : Finset (E.GaugeCoord θ m t)} {γ : E.gaugeAssignment J}
variable {d : Bool} {Y : E.Public θ m t}

theorem fractional (hJ : J.Nonempty) :
    0 < 1/(2:ℝ)^J.card ∧ 1/(2:ℝ)^J.card < 1 := by
  refine ⟨by positivity,?_⟩
  rw [div_lt_iff₀ (by positivity),one_mul]
  exact one_lt_pow₀ (by norm_num) (card_pos.mpr hJ).ne'

theorem bias_support (hJ : J.Nonempty) :
    (fun x => bias j d Y u J γ x ≠ 0) = prefixAt j d Y u := by
  funext x
  obtain ⟨hp,hu⟩ := fractional hJ
  apply propext
  by_cases hx : prefixAt j d Y u x
  · refine ⟨fun _ => hx,fun _ => ?_⟩
    simp only [bias,hx,ite_true,bit]
    split <;> linarith
  · simp [bias,hx]

def ReadOn (j : E.TargetCoord θ m t) (d : Bool) (Y : E.Public θ m t) (u : E.Prefix θ m t)
    (J : Finset (E.GaugeCoord θ m t)) :=
  ∀ x y, prefixAt j d Y u x → prefixAt j d Y u y →
    ∀ i, i ∈ J → E.gaugeValue x.val i = E.gaugeValue y.val i

theorem ReadOn.one (h : ReadOn j d Y u J) (γ : E.gaugeAssignment J) :
    SortedBudget.OneSign (bias j d Y u J γ) := by
  by_cases hx : ∃ x, prefixAt j d Y u x ∧ gauge J γ x.val
  · obtain ⟨x,hx,hg⟩ := hx
    left
    intro y
    by_cases hy : prefixAt j d Y u y
    · have h₀ : gauge J γ y.val := fun i hi => (h y x hy hx i hi).trans (hg i hi)
      have hh : 1 ≤ (2:ℝ)^J.card := one_le_pow₀ (by norm_num)
      simp only [bias,hy,ite_true,bit,h₀,sub_nonneg]
      rwa [div_le_iff₀ (by positivity),one_mul]
    · simp [bias,hy]
  right
  intro x
  by_cases hu : prefixAt j d Y u x
  · have hn : ¬ gauge J γ x.val := fun he => hx ⟨x,hu,he⟩
    simp [bias,hu,bit,hn]
  · simp [bias,hu]

theorem read_iff (hJ : J.Nonempty) :
    (∀ γ, SortedBudget.OneSign (bias j d Y u J γ)) ↔ ReadOn j d Y u J := by
  refine ⟨?_,ReadOn.one⟩
  intro h x y hx hy i hi
  let a : E.gaugeAssignment J := fun k => E.gaugeValue x.val k.val
  have ha : gauge J a x.val := fun _ _ => rfl
  have hp : 0 < bias j d Y u J a x := by simpa [bias,hx,bit,ha] using (fractional hJ).2
  have hh := (h a).resolve_right fun hn => hp.not_ge (hn x)
  have he : gauge J a y.val := by
    by_contra hn
    have hu := hh y
    simp [bias,hy,bit,hn] at hu
    exact hu.not_gt (by positivity)
  exact (he i hi).symm


end Mettapedia.Computability.PNP.V13Joint
