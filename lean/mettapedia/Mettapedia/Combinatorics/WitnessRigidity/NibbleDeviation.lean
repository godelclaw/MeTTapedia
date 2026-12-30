import Mettapedia.Combinatorics.WitnessRigidity.NibbleStar

/-!
# Finite absolute degree error from a bound on local survival tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


variable [Fintype E] [Fintype X]


def liveAt (H : E → Finset V) (L : Finset V) (v : V) :=
  (star H v).filter (fun e => H e ⊆ L)

def deviation (k : ℕ) (D h : ℝ) (H : E → Finset V) (v : V) (L : Finset V) :=
  (((star H v).filter (fun e => (H e).erase v ⊆ L)).card : ℝ) - D * h^(k-1)

omit [Fintype E] [Fintype X] in
theorem hit_count (A : Finset E) (P : E → Prop) [DecidablePred P] :
    ((A.filter P).card : ℝ) = ∑ e ∈ A, hit (P e) := by
  rw [card_filter]
  push_cast
  exact sum_congr rfl fun e _ => by by_cases h : P e <;> simp [h,hit]

omit [Fintype X] in
theorem Regular.deviation_eq (g : Regular H k D δ) (h : ℝ) (v : V) (L : Finset V) :
    deviation k D h H v L = ∑ e ∈ star H v, edgeError k h H v e L := by
  unfold deviation edgeError atom
  rw [hit_count,sum_sub_distrib,sum_const,nsmul_eq_mul,g.degree]

omit [Fintype X] in
theorem live_deviation (H : E → Finset V) (hv : v ∈ L) :
    deviation k D h H v L = (liveAt H L v).card - D*h^(k-1) := by
  have he (e : E) : (H e).erase v ⊆ L ↔ H e ⊆ L := by
    refine ⟨fun hs x hx => ?_,fun hs => erase_subset _ _ |>.trans hs⟩
    by_cases h : x = v
    · exact h ▸ hv
    exact hs (mem_erase.mpr ⟨h,hx⟩)
  simp_rw [deviation,he]
  rfl

theorem Accurate.deviation_sq (r : Accurate μ F k h ρ) (g : Regular H k D δ) (v : V) :
    mean μ (fun i => (deviation k D h H v (F i))^2) ≤ D^2*(3*ρ + k*δ) := by
  have hh := sum_le_sum (s := star H v) fun _ he => r.star_bound g he
  rw [sum_const,nsmul_eq_mul,g.degree,← mul_assoc] at hh
  simp_rw [g.deviation_eq,sq,sum_mul,mul_sum,mean_sum]
  exact hh

theorem Accurate.deviation_le (r : Accurate μ F k h ρ) (g : Regular H k D δ) (v : V) :
    mean μ (fun i => |deviation k D h H v (F i)|) ≤ D*√(3*ρ+k*δ) := by
  have he := mean_abs r.dist (r.deviation_sq g v)
  rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq g.pos.le] at he

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
