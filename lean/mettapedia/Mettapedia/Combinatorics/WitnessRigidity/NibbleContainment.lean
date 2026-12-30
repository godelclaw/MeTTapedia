import Mettapedia.Combinatorics.WitnessRigidity.NibbleMatching

/-!
# Bounding the probability that a fixed set of indices is accepted
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


variable [Fintype E] {w : E → Bool}
variable {R : Finset E}


theorem split_marks (H : E → Finset V) (L : Finset V) (R A : Finset E) (w : E → Bool) :
    hit (A ⊆ collect H L R w) ≤ ∑ B ∈ A.powerset,
      hit (B ⊆ R) * hit (∀ e ∈ A \ B, w e = true) := by
  by_cases ha : A ⊆ collect H L R w
  · have hh : ∀ e ∈ A \ (A ∩ R), w e = true := by
      intro e he
      obtain ⟨he,hr⟩ := mem_sdiff.mp he
      exact wins_mark ((mem_union.mp (ha he)).resolve_left
        (fun hr' => hr (mem_inter.mpr ⟨he,hr'⟩)))
    apply le_trans _ (single_le_sum (f := fun B => hit (B ⊆ R) *
      hit (∀ e ∈ A \ B, w e = true)) (fun _ _ => mul_nonneg (hit_nonneg _) (hit_nonneg _))
        (mem_powerset.mpr (show A ∩ R ⊆ A from inter_subset_left)))
    rw [hit_true ha,hit_true inter_subset_right,hit_true hh,one_mul]
  rw [hit_false ha]
  exact sum_nonneg fun _ _ => mul_nonneg (hit_nonneg _) (hit_nonneg _)

omit [Fintype E] in
theorem power_add (A : Finset E) (a b : ℝ) :
    (∑ B ∈ A.powerset, a^B.card * b^(A \ B).card) = (a+b)^A.card := by
  simpa only [prod_const] using (Finset.prod_add (fun _ => a) (fun _ => b) A).symm

variable [Fintype X] {C : X → Finset E}

def Sparse (μ : X → ℝ) (C : X → Finset E) (a : ℝ) :=
  ∀ A : Finset E, mean μ (fun i => hit (A ⊆ C i)) ≤ a^A.card

def accum (H : E → Finset V) (F : X → Finset V) (C : X → Finset E)
    (x : X × (E → Bool)) := collect H (F x.1) (C x.1) x.2

theorem Sparse.update (hs : Sparse μ C a) (hm : CrossMass.Distribution μ)
    (hd : 0 < D) (hp : 0 ≤ ε) (H : E → Finset V) (F : X → Finset V) :
    Sparse (step E D ε μ) (accum H F C) (a+ε/D) := by
  intro A
  apply (mean_mono (step_law E hm hd hp)
    (fun z => split_marks H (F z.1) (C z.1) A z.2)).trans
  rw [mean_sum,← power_add]
  apply sum_le_sum
  intro B _
  rw [step,tensor_mean]
  simp_rw [mean_smul,fixed_bits,mul_comm (hit (B ⊆ _)),mean_smul]
  rw [mul_comm (a^_)]
  exact mul_le_mul (pow_le_pow_left₀ (chance_nn hd hp) (chance_le _ _) _) (hs B)
    (sum_nonneg fun _ _ => mul_nonneg (hm.pos _) (hit_nonneg _)) (by positivity)

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
