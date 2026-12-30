import Mettapedia.Combinatorics.WitnessRigidity.NibbleProcess

/-!
# Existence of a finite experiment and its expected uncovered fraction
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


variable [Fintype V] [Fintype X] {C : X → Finset E}


omit [Fintype E] in
theorem start (H : E → Finset V) (k : ℕ) (D δ ε : ℝ) :
    Process H k D δ ε 0 (fun _ : Unit => 1) (fun _ => univ) (fun _ => ∅) := by
  have hm : CrossMass.Distribution (fun _ : Unit => (1:ℝ)) :=
    ⟨fun _ => zero_le_one,by simp⟩
  refine ⟨fun _ => ⟨by simp [Matching],by simp⟩,?_,?_,?_⟩
  · rw [target,error]
    refine ⟨hm,zero_le_one,le_refl _,le_refl _,fun S _ => ?_⟩
    simp [survive,mean,hit]
  · intro A
    rw [mean_const hm]
    by_cases h : A = ∅
    · simp [h,hit]
    simp [h,hit]
  rw [mean_const hm]
  simp [waste]

theorem Regular.run (g : Regular H k D δ) (hp : 0 ≤ ε) (t : ℕ) :
    ∃ (X : Type) (_i : Fintype X) (μ : X → ℝ) (F : X → Finset V) (C : X → Finset E),
      Process H k D δ ε t μ F C := by
  induction t with
  | zero => exact ⟨Unit,inferInstance,_,_,_,start H k D δ ε⟩
  | succ t ih =>
    obtain ⟨X,i,μ,F,C,r⟩ := ih
    exact ⟨X × (E → Bool),inferInstance,_,_,_,r.next g hp⟩

theorem Accurate.remaining (r : Accurate μ F k h ρ) :
    mean μ (fun i => ((F i).card : ℝ)) ≤ Fintype.card V * (h+ρ) := by
  have he (v : V) : mean μ (fun i => hit (v ∈ F i)) ≤ h+ρ := by
    have hh := (abs_le.mp (r.err {v} (by rw [card_singleton]; exact le_max_left ..))).2
    simp only [survive,singleton_subset_iff,card_singleton,pow_one] at hh
    linarith
  have hh (i : X) : ((F i).card : ℝ) = ∑ v, hit (v ∈ F i) := by
    simpa using hit_count univ (fun v => v ∈ F i)
  simp_rw [hh,mean_sum]
  simpa only [sum_const,nsmul_eq_mul,card_univ] using sum_le_sum (s := univ) fun v _ => he v

def miss (k : ℕ) (δ ε : ℝ) (t : ℕ) :=
  target k ε t + error k ε δ t + k*t*ε^2

omit [Fintype E] in
theorem Process.uncovered (r : Process H k D δ ε t μ F C) :
    mean μ (fun i => (Fintype.card V:ℝ) - k*((C i).card:ℝ)) ≤
      Fintype.card V * miss k δ ε t := by
  have hh (i : X) : (Fintype.card V:ℝ) - k*((C i).card:ℝ) =
      waste k (C i) (F i) + (F i).card := by unfold waste; ring
  simp_rw [hh,mean_add]
  unfold miss
  linarith [r.discarded,r.live.remaining]

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
