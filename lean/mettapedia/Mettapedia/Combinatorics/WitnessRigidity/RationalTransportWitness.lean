import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportOptimal
import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportUniversal

/-!
# Reducing optimal plans without any new edges, preserving every price they optimize
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical
open JointTest TreeTransport UniformTransport

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {u : I × X × Y → ℝ} {w : X ⊕ Y → ℝ}
variable {p : X → ℝ} {q : Y → ℝ}
open LayerTransport

variable [Nonempty I]

theorem witnesses (hp : Law p)
    (c : X → Y → ℝ) (d : I → X → Y → ℝ) (π : I → X × Y → ℝ)
    (hj : ∀ i, Joint p q (π i)) (hh : ∀ i, Best p q (π i) (d i)) :
    ∃ r s, ∃ (ρ : I → X × Y → ℝ) (m : ℕ), Law r ∧ Law s ∧ Uses p r ∧ Uses q s ∧
      Pinned I r s ∧ gain c d p q ≤ gain c d r s ∧
      0 < m ∧ m ≤ ceiling I (X ⊕ Y) ∧ Counts m r ∧ Counts m s ∧
      ∀ i, Joint r s (ρ i) ∧ Uses (π i) (ρ i) ∧ Counts m (ρ i) ∧
        ∀ e, Best p q (π i) e → Best r s (ρ i) e := by
  let x : I × X × Y → ℝ := fun z => π z.1 z.2
  have hx : Plans x (pair p q) := plans hp hj
  obtain ⟨v,z,hv,hs,hk,hl⟩ := reduce hx c d
  obtain ⟨m,hm,hb,h₁,h₂,h₃⟩ := small_counts hv hk
  have he : gain c d p q = score c d x (pair p q) := by
    have hs' : snd (pair p q) = q := by funext y; simp [pair,snd]
    unfold score gain
    rw [hs',show fst (pair p q) = p from rfl]
    exact congrArg (_ - ·) (sum_congr rfl fun i _ => (hh i).value_eq (hj i))
  refine ⟨_,_,slice v,m,hv.laws.1,hv.laws.2,smaller_fst hx hv hs,smaller_snd hx hv hs,
    pinned hv hk,he.le.trans (hl.trans (gain_le hv c d)),hm,hb,h₁,h₂,?_⟩
  intro i
  have hsub : Uses (π i) (slice v i) := fun e => hs (i,e)
  exact ⟨hv.joint i,hsub,fun e => h₃ (i,e),
    fun _ h => preserves (hj i) h hv.laws.1 (hv.joint i) hsub⟩

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
