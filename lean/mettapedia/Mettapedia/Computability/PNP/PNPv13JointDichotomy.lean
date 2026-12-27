import Mettapedia.Computability.PNP.PNPv13JointVacuity

/-!
# Full or null conditioning in the directly sorted gauge subcatalogue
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
variable [LinearOrder (World j false)] [LinearOrder (World j true)]
variable {Γ : V13FiniteCoupling (E.World θ m t)}

def FairSafe (j : E.TargetCoord θ m t) [LinearOrder (World j false)] [LinearOrder (World j true)]
    (Y₀ Y₁ : E.Public θ m t) (u v : E.Prefix θ m t) (J : Finset (E.GaugeCoord θ m t)) :=
  (∀ γ d, Safe j (leftTest Y₀ Y₁ u v J γ d)) ∧ (∀ γ d, Safe j (rightTest Y₀ Y₁ u v J γ d))

theorem Valid.live_iff (h : Valid j b coherent Γ)
    (hJ : J.Nonempty) (hl : ∀ i, i ∈ J → i ∉ E.gaugeSupport u)
    (hr : ∀ i, i ∈ J → i ∉ E.gaugeSupport v)
    (he : Γ.conditionDefined (paired Y₀ Y₁ u v)) :
    FairSafe j Y₀ Y₁ u v J ↔
      (∀ z, prefixAt j false Y₀ u z) ∧ (∀ z, prefixAt j true Y₁ v z) := by
  constructor
  · intro hs
    have hh : ¬ Γ.probability (paired Y₀ Y₁ u v) ≤ 0 := not_le.mpr he
    rw [probability,event_zero (flat_law Γ).nn] at hh
    push Not at hh
    obtain ⟨⟨x,y⟩,hp,hxy⟩ := hh
    exact ⟨right_live hJ h.1 hs.2
      (fun γ => h.2 ⟨_,.right Y₀ Y₁ u v J γ hl hr true⟩) hp hxy,
      left_live hJ h.1 hs.1
      (fun γ => h.2 ⟨_,.left Y₀ Y₁ u v J γ hl hr true⟩) hp hxy⟩
  · rintro ⟨hx,hy⟩
    exact ⟨(left_exact hJ).mpr (.inl (.inl hy)),(right_exact hJ).mpr (.inl (.inl hx))⟩

theorem Valid.dichotomy (h : Valid j b coherent Γ)
    (hJ : J.Nonempty) (hl : ∀ i, i ∈ J → i ∉ E.gaugeSupport u)
    (hr : ∀ i, i ∈ J → i ∉ E.gaugeSupport v)
    (hs : FairSafe j Y₀ Y₁ u v J) :
    Γ.probability (paired Y₀ Y₁ u v) = 0 ∨ Γ.probability (paired Y₀ Y₁ u v) = 1 := by
  have hn : 0 ≤ Γ.probability (paired Y₀ Y₁ u v) := by
    rw [probability]
    exact bit_nonneg (flat_law Γ).nn _
  rcases hn.eq_or_lt with he|he
  · exact .inl he.symm
  obtain ⟨hx,hy⟩ := (h.live_iff hJ hl hr (Y₀ := Y₀) (Y₁ := Y₁) he).mp hs
  right
  have hm : Phases j Γ := h.1
  rw [probability,mean,← (flat_law Γ).total]
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  rcases ((flat_law Γ).nn (x,y)).eq_or_lt with hz|hz
  · simp [← hz]
  have hw : paired Y₀ Y₁ u v x y :=
    ⟨hx ⟨x,(hm.live hz).1⟩,hy ⟨y,(hm.live hz).2⟩⟩
  simp [bit,hw]


end Mettapedia.Computability.PNP.V13Joint
