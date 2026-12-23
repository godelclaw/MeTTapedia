import Mettapedia.Computability.PNP.PNPv13JointCertificate
import Mettapedia.Combinatorics.WitnessRigidity.ObservationLawVariation

/-!
# Locate a public parity discrepancy before imposing pair coherence

Use positive mass directly. The support flag of the ensemble is a
separate field whose relationship to the law need not be assumed.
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
open Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw

abbrev Neutral (E : V13QuantitativeEnsemble) (θ : E.Parameter) (m t : ℕ) :=
  {r : E.PublicPrimitive θ m t // r ∈ E.fullPublicSyntax θ m t ∧ E.declaredNeutralPrimitive r}

def scan (x : E.World θ m t) (r : Neutral E θ m t) := E.primitiveValue r.val x

def reading (s : Finset (Neutral E θ m t)) (x : E.World θ m t) : s → Bool :=
  read s (scan x)

def Rigid (j : E.TargetCoord θ m t) : Prop :=
  ∀ x y : E.World θ m t,
    0 < (E.law θ m t).mass x → 0 < (E.law θ m t).mass y →
    E.publicInput x = E.publicInput y → E.targetBit x j = E.targetBit y j

theorem phase_side {d : Bool} {x : E.World θ m t} (hx : 0 < marginal j d x) :
    0 < (E.law θ m t).mass x ∧ E.targetBit x j = d := by
  rw [marginal,phase_formula] at hx
  split at hx
  · rename_i h
    refine ⟨?_,h⟩
    rcases ((E.law θ m t).mass_nonnegative x).eq_or_lt with he|he
    · simp [← he] at hx
    exact he
  exact False.elim (lt_irrefl _ hx)

theorem scan_disjoint (neutral : V13D31PublicSyntaxNeutrality E)
    (visible : V13FullPublicSyntaxObservability E) (rigid : Rigid j)
    (x y : E.World θ m t) (hx : 0 < marginal j false x) (hy : 0 < marginal j true y) :
    scan x ≠ scan y := by
  intro he
  have ha := phase_side hx
  have hb := phase_side hy
  have heq : E.publicInput x = E.publicInput y := by
    apply visible.publicInput_ext θ m t
    intro r hr
    exact congrFun he ⟨r,hr,neutral.every_public_template_primitive_neutral θ m t r hr⟩
  have hh := rigid x y ha.1 hb.1 heq
  rw [ha.2,hb.2] at hh
  contradiction

def Core (j : E.TargetCoord θ m t) (s : Finset (Neutral E θ m t)) : Prop :=
  s.Nonempty ∧
  2 ^ (s.card - 1) ≤ min (Fintype.card (Live (marginal j false)))
    (Fintype.card (Live (marginal j true))) ∧
  ¬ Equal (marginal j false) (marginal j true) (reading s) (reading s) ∧
  Deletions (marginal j false) (marginal j true) (reading s) (reading s)

theorem core_exists (neutral : V13D31PublicSyntaxNeutrality E)
    (visible : V13FullPublicSyntaxObservability E) (rigid : Rigid j)
    (h : ∀ d, E.conditionDefinedAt θ m t (side j d)) :
    ∃ s, Core j s := by
  have hp : Law (marginal j false) := phase_law (h false)
  have hq : Law (marginal j true) := phase_law (h true)
  have hn := separated_gap hp hq (scan_disjoint neutral visible rigid)
  obtain ⟨s,hs,he,hd,hc⟩ := small_core hp hq
    (mt (gap_zero hp hq).mpr (show gap (marginal j false) (marginal j true) scan scan ≠ 0 by
      rw [hn]; exact one_ne_zero))
  exact ⟨s,hs,hc,he,hd⟩

end Mettapedia.Computability.PNP.V13Joint
