import Mettapedia.Computability.PNP.PNPv13JointLifted

/-!
# Every revealed gauge needs a charge if the opposite side has a blank prefix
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
variable {Γ : V13FiniteCoupling (E.World θ m t)} {i : E.GaugeCoord θ m t}

theorem Valid.revealed (h : Valid j b coherent Γ)
    {x : E.World θ m t} (hx : 0 < (E.law θ m t).mass x)
    (hj : E.targetBit x j = false) (hu : E.prefixConsistent u x)
    (hv : ∀ y, E.prefixConsistent v y) (hi : i ∉ E.gaugeSupport v)
    (hr : ∀ z, E.prefixConsistent u z → E.gaugeValue z i = E.gaugeValue x i) :
    i ∈ E.gaugeSupport u := by
  by_contra hn
  have hp := marginal_pos h.separate.1 hx hj
  have hh : Joint (marginal j false) (marginal j true) (flatten Γ) := margins_iff.mp h.1
  obtain ⟨y,hy⟩ : ∃ y, 0 < flatten Γ (x,y) := by
    by_contra! h
    exact hp.not_ge ((hh.row x).symm.trans_le (sum_nonpos fun y _ => h y))
  let J := ({i} : Finset (E.GaugeCoord θ m t))
  let a : E.gaugeAssignment J := fun k => E.gaugeValue x k.val
  have hl : ∀ k, k ∈ J → k ∉ E.gaugeSupport u := by simpa [J] using hn
  have ht : ∀ k, k ∈ J → k ∉ E.gaugeSupport v := by simpa [J] using hi
  let Y := E.publicInput x
  let Z := E.publicInput y
  have hd := h.2 ⟨_,.left Y Z u v J a hl ht true⟩
  have hc : Γ.conditionDefined (paired Y Z u v) := by
    apply lt_of_not_ge
    rw [probability]
    intro he
    exact (event_zero (flat_law Γ).nn _).mp he (x,y) hy ⟨⟨rfl,hu⟩,rfl,hv _⟩
  have hw := (upper_iff _ _ _).mp hd hc
  have he : (fun z k => gauge J a z ∧ paired Y Z u v z k) = paired Y Z u v := by
    ext z k
    refine and_iff_right_of_imp ?_
    intro h l hmem
    have hl : l = i := mem_singleton.mp hmem
    subst l
    exact hr z h.1.2
  rw [V13FiniteCoupling.conditionalProbability,he,div_self (ne_of_gt hc)] at hw
  exact (fractional (singleton_nonempty i)).2.not_ge hw


end Mettapedia.Computability.PNP.V13Joint
