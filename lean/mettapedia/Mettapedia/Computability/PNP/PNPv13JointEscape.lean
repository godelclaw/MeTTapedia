import Mettapedia.Computability.PNP.PNPv13JointSubcatalogue
import Mettapedia.Computability.PNP.PNPv13NeutralSyntaxCouplingObstruction

/-!
# Vacuity of the public guard and total disagreement in the rigid regime
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Joint

open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open scoped Classical
set_option autoImplicit false

attribute [local instance] V13QuantitativeEnsemble.worldFintype
variable {E : V13QuantitativeEnsemble} {θ : E.Parameter} {m t : ℕ} {j : E.TargetCoord θ m t}

variable {Γ : V13FiniteCoupling (E.World θ m t)} {b : ℝ} {coherent : Prop}

theorem Phases.live (h : Phases j Γ) {x y : E.World θ m t} (hz : 0 < flatten Γ (x,y)) :
    0 < marginal j false x ∧ 0 < marginal j true y :=
  ⟨hz.trans_le ((margins_iff.mp h).le_row x y),hz.trans_le ((margins_iff.mp h).le_col x y)⟩

theorem Rigid.separate (rigid : Rigid j) {x y : E.World θ m t}
    (hx : 0 < marginal j false x) (hy : 0 < marginal j true y) :
    E.publicInput x ≠ E.publicInput y := by
  intro he
  have ha := phase_side hx
  have hb := phase_side hy
  have hh := rigid x y ha.1 hb.1 he
  rw [ha.2,hb.2] at hh
  contradiction

theorem Rigid.guarded (rigid : Rigid j) (h : Phases j Γ) : Guarded Γ :=
  guarded_iff.mpr fun _ _ hz he =>
    (rigid.separate (h.live hz).1 (h.live hz).2 he).elim

theorem outside_one {S : Type*} (f : E.World θ m t → S) :
    mean (flatten Γ) (bit (outside f f)) = 1 ↔
      ∀ x y, 0 < flatten Γ (x,y) → f x ≠ f y := by
  have hp := flat_law Γ
  let pair := fun z : E.World θ m t × E.World θ m t => f z.1 = f z.2
  have hh : mean (flatten Γ) (bit (outside f f)) = 1 - mean (flatten Γ) (bit pair) :=
    complement hp pair
  rw [hh]
  have hn := bit_nonneg hp.nn pair
  have he : (∀ x y, 0 < flatten Γ (x,y) → f x ≠ f y) ↔
      mean (flatten Γ) (bit pair) ≤ 0 := by
    rw [event_zero hp.nn]
    rw [Prod.forall]
  rw [he]
  constructor <;> intro H <;> linarith

theorem Rigid.changes_one (rigid : Rigid j) (h : Phases j Γ) :
    changes Γ = 1 :=
  (outside_one E.publicInput).mpr fun _ _ hz => rigid.separate (h.live hz).1 (h.live hz).2

theorem Rigid.total_failure (rigid : Rigid j) (h : Phases j Γ)
    (neutral : V13D31PublicSyntaxNeutrality E) (visible : V13FullPublicSyntaxObservability E) :
    mean (flatten Γ) (bit (outside scan scan)) = 1 :=
  (outside_one scan).mpr fun x y hz =>
    scan_disjoint neutral visible rigid x y (h.live hz).1 (h.live hz).2

theorem Rigid.no_balance (rigid : Rigid j) (h : Defined j)
    (neutral : V13D31PublicSyntaxNeutrality E) (visible : V13FullPublicSyntaxObservability E) :
    ¬ Balanced j := by
  intro he
  obtain ⟨Γ,hΓ,hu⟩ := unconditional_possible.mpr ⟨h,he⟩
  have hn := (outside_one scan).mp (rigid.total_failure hΓ neutral visible)
  obtain ⟨x,y,hz⟩ := Γ.exists_mass_pos
  exact hn x y hz (unconditional_iff.mp hu x y hz)


end Mettapedia.Computability.PNP.V13Joint
