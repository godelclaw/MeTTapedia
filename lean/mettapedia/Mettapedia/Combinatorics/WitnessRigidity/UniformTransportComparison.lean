import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportScale

/-!
# A uniform test for comparing one price to the sum of two optima

The three tables can be arbitrary real arrays. The comparison holds for
all laws iff it holds for uniform laws on subsets of the same size.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


variable {X Y : Type*} [Fintype X] [Fintype Y]

def Respond (c d e : X → Y → ℝ) (K : ℝ)
    (p : X → ℝ) (q : Y → ℝ) (π ρ : X × Y → ℝ) : Prop :=
  ∃ σ, Joint p q σ ∧ cost σ c ≤ cost π d + cost ρ e + K * ∑ x, p x

variable {p : X → ℝ} {q : Y → ℝ} {π ρ : X × Y → ℝ} {c d e : X → Y → ℝ} {K : ℝ}

theorem Respond.add {r : X → ℝ} {s : Y → ℝ} {μ ν : X × Y → ℝ}
    (h : Respond c d e K p q π ρ) (k : Respond c d e K r s μ ν) {a : ℝ} (ha : 0 ≤ a) :
    Respond c d e K (p + a • r) (q + a • s) (π + a • μ) (ρ + a • ν) := by
  obtain ⟨σ,hσ,hc⟩ := h
  obtain ⟨τ,hτ,ht⟩ := k
  refine ⟨σ+a • τ,combine hσ (scale hτ ha),?_⟩
  simp only [cost_add,cost_scale,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]
  linarith [mul_le_mul_of_nonneg_left ht ha]

theorem respond (h : Joint p q π) (k : Joint p q ρ)
    (test : ∀ B : Block X Y, Within B.a π → Within B.b ρ →
      Respond c d e K (mark (rows B.a)) (mark (cols B.a)) (mark B.a) (mark B.b)) :
    Respond c d e K p q π ρ := by
  apply block_induction (Respond c d e K) h k
  · exact ⟨0,⟨fun _ => le_rfl,by simp,by simp⟩,by simp [cost,mean]⟩
  exact fun B h₁ h₂ _ ht _ _ _ _ ih => ih.add (test B h₁ h₂) ht.le

theorem Block.response (B : Block X Y)
    (h : value (uniform (rows B.a)) (uniform (cols B.a)) c ≤
      cost (uniform B.a) d + cost (uniform B.b) e + K) :
    Respond c d e K (mark (rows B.a)) (mark (cols B.a)) (mark B.a) (mark B.b) := by
  have hr : (rows B.a).Nonempty := B.live.image _
  have hs : (cols B.a).Nonempty := B.live.image _
  obtain ⟨σ,hσ,he⟩ := attained (uniform_law hr) (uniform_law hs) c
  have hσ' := scale hσ (a := (B.a.card : ℝ)) (by positivity)
  have hc : (B.a.card : ℝ) • uniform (rows B.a) = mark (rows B.a) := by
    rw [← B.left.1,uniform_scale _ hr]
  have hc' : (B.a.card : ℝ) • uniform (cols B.a) = mark (cols B.a) := by
    rw [← B.left.2,uniform_scale _ hs]
  rw [hc,hc'] at hσ'
  refine ⟨_,hσ',?_⟩
  rw [cost_scale,he,mark_sum,B.left.1]
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [mul_add,mul_add,block_unit _ _ B.live]
  have hb : B.b.Nonempty := card_pos.mp (by rw [B.count]; exact B.pos)
  have hh := block_unit B.b e hb
  rw [B.count] at hh
  rw [hh,mul_comm _ K]


end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
