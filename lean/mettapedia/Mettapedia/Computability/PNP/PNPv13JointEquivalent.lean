import Mettapedia.Computability.PNP.PNPv13JointCatalogue

/-!
# Exact reconstruction of the coupling record at a fixed leakage bound
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Joint

open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open scoped Classical
set_option autoImplicit false

attribute [local instance] V13QuantitativeEnsemble.worldFintype
variable {E : V13QuantitativeEnsemble} {G : V13M4LayeredGeometry E}
  {C : V13M4LocalComponents E G}
variable {θ : E.Parameter} {m t : ℕ} {j : E.TargetCoord θ m t}
variable {b : E.Parameter → ℕ → ℕ → ℝ} {coherent : Prop}

theorem extract (D : V13D48CompatibleCouplings E G C)
    (h : coherent → V13Definition7NeutralPairCoherence E G C D)
    (j : E.TargetCoord θ m t) :
    Valid j (D.couplingLeakageBound θ m t) coherent (D.coupling θ m t j) := by
  refine ⟨⟨D.left_phase_marginal θ m t j,D.right_phase_marginal θ m t j⟩,?_⟩
  rintro ⟨d,hd⟩
  cases hd with
  | same r H hr hn hh =>
    exact (exclude_iff _).mpr
      (D.neutral_public_atoms_zero_on_same_public_relations θ m t j r H hr hn hh)
  | buffer y z u v a hu hv hl hr =>
    exact (upper_iff _ _ _).mpr
      (D.buffer_max_qSSM_coupling_compatible θ m t j y z u v a hu hv hl hr)
  | left y z u v J γ hl hr d =>
    apply (fair_iff _ _ _ (Γ := D.coupling θ m t j)).mpr _ d
    intro hc
    exact (D.unsupported_gauge_coupled_product_fair θ m t j y z u v J γ hl hr hc).1
  | right y z u v J γ hl hr d =>
    apply (fair_iff _ _ _ (Γ := D.coupling θ m t j)).mpr _ d
    intro hc
    exact (D.unsupported_gauge_coupled_product_fair θ m t j y z u v J γ hl hr hc).2
  | full hc r hr hn =>
    apply (exclude_support _).mpr
    intro x y hp
    exact not_not.mpr ((h hc).pair_neutral_on_coupling_support θ m t j r hr hn x y hp)

/-- The optional extra clause is off for D.48 alone and on for the
conjunction with Definition 7.4. No global M4 construction is assumed. -/
theorem record_iff (G : V13M4LayeredGeometry E) (C : V13M4LocalComponents E G)
    (hb : ∀ θ m t, 0 ≤ b θ m t) :
    (∃ D : V13D48CompatibleCouplings E G C, D.couplingLeakageBound = b ∧
      (coherent → V13Definition7NeutralPairCoherence E G C D)) ↔
    ∀ θ m t (j : E.TargetCoord θ m t), ∃ Γ, Valid j (b θ m t) coherent Γ := by
  constructor
  · rintro ⟨D,rfl,hc⟩ θ m t j
    exact ⟨_,extract D hc j⟩
  intro h
  choose Γ hΓ using h
  let D : V13D48CompatibleCouplings E G C := {
    coupling := Γ
    left_phase_marginal := fun θ m t j => (hΓ θ m t j).1.left
    right_phase_marginal := fun θ m t j => (hΓ θ m t j).1.right
    neutral_public_atoms_zero_on_same_public_relations := fun θ m t j r H hr hn hh =>
      (exclude_iff _).mp ((hΓ θ m t j).2 ⟨_,.same r H hr hn hh⟩)
    couplingLeakageBound := b
    couplingLeakageBound_nonnegative := hb
    buffer_max_qSSM_coupling_compatible := fun θ m t j y z u v a hu hv hl hr =>
      (upper_iff _ _ _).mp ((hΓ θ m t j).2 ⟨_,.buffer y z u v a hu hv hl hr⟩)
    unsupported_gauge_coupled_product_fair := by
      intro θ m t j y z u v J γ hl hr
      have hl' := (fair_iff (Γ := Γ θ m t j) (fun x _ => gauge J γ x)
        (paired y z u v) (1/(2:ℝ)^J.card)).mp
        (fun d => (hΓ θ m t j).2 ⟨_,.left y z u v J γ hl hr d⟩)
      have hr' := (fair_iff (Γ := Γ θ m t j) (fun _ x => gauge J γ x)
        (paired y z u v) (1/(2:ℝ)^J.card)).mp
        (fun d => (hΓ θ m t j).2 ⟨_,.right y z u v J γ hl hr d⟩)
      exact fun he => ⟨hl' he,hr' he⟩
  }
  refine ⟨D,rfl,fun hc => ⟨?_⟩⟩
  intro θ m t j r hr hn x y hp
  have he := (exclude_support (Γ := Γ θ m t j) _).mp
    ((hΓ θ m t j).2 ⟨_,.full hc r hr hn⟩) x y hp
  exact not_not.mp he

end Mettapedia.Computability.PNP.V13Joint
