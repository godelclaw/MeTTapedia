import Mettapedia.Computability.PNP.PNPv13JointAction

/-!
# The full unsupported gauge block is conditionally uniform on both sides
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Support

open Finset V13Joint Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical
set_option autoImplicit false

variable {m t : ℕ}

variable {s : Mask} {j : Index t} {b : ℝ} {coherent : Prop}
variable {Γ : V13FiniteCoupling (Sample m t)}
variable {δ : V13M4ConcreteGaugeVector m}
variable {Y Z : V13M4ConcretePublic m t} {u v : Prefix m} {J : Finset (Site m)}
variable {γ : V13M4ConcreteGaugeAssignment J}

theorem orbit_law (hc : Covers s m)
    (hu : ∀ i, i ∈ J → i ∉ s u) (hv : ∀ i, i ∈ J → i ∉ s v)
    (h : First j Γ) (he : aligned (exchange j δ) Γ)
    (hw : Γ.conditionDefined (window Y Z u v)) (γ : V13M4ConcreteGaugeAssignment J) :
    Γ.conditionalProbability (fun x _ => v13M4ConcreteGaugeEvent J γ x) (window Y Z u v)
        = 1/(2:ℝ)^J.card ∧
    Γ.conditionalProbability (fun _ y => v13M4ConcreteGaugeEvent J γ y) (window Y Z u v)
        = 1/(2:ℝ)^J.card := by
  obtain ⟨hd,h₀⟩ := he.condition h hw (fun x _ => v13M4ConcreteGaugeEvent J γ x)
  obtain ⟨_,h₁⟩ := he.condition h hw (fun _ y => v13M4ConcreteGaugeEvent J γ y)
  have hh := v13M4Concrete_conditionalGaugeProduct_of_invariant J
    (source j δ Y Z u v) hd (invariant hc hu hv)
  rw [h₀,h₁,translate]
  exact ⟨hh _,hh _⟩

theorem sufficient (hc : Covers s m) (h : First j Γ) (he : aligned (exchange j δ) Γ)
    (hb : 0 ≤ b) (coherent : Prop) : Fits s m j b coherent Γ := by
  refine ⟨h,?_⟩
  rintro ⟨_,hd⟩
  cases hd with
  | same r H hr hn hh =>
    apply (exclude_iff (Γ := Γ) _).mpr
    exact he.avoids _ fun x hx => hx.2 (matched j δ r x)
  | full h' r hr hn =>
    apply (exclude_iff (Γ := Γ) _).mpr
    exact he.avoids _ fun x hx => hx (matched j δ r x)
  | buffer Y Z u v a hu hv hl hr =>
    apply (upper_iff (Γ := Γ) _ _ _).mpr
    intro _
    exact (he.zero _ _ (fun x hx => hx rfl)).trans_le
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hb))
  | left Y Z u v J γ hu hv d =>
    apply (fair_iff _ _ _ (Γ := Γ)).mpr _ d
    exact fun hw => (orbit_law (Y := Y) (Z := Z) (u := u) (v := v) (J := J)
      hc hu hv h he hw γ).1
  | right Y Z u v J γ hu hv d =>
    apply (fair_iff _ _ _ (Γ := Γ)).mpr _ d
    exact fun hw => (orbit_law (Y := Y) (Z := Z) (u := u) (v := v) (J := J)
      hc hu hv h he hw γ).2

end Mettapedia.Computability.PNP.V13Support
