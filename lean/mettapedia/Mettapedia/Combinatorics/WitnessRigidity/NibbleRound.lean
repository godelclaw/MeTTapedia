import Mettapedia.Combinatorics.WitnessRigidity.NibbleSampling
import Mettapedia.Combinatorics.WitnessRigidity.NibblePropagation

/-!
# Deleting vertices of all marked live edges implements the forecast
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


def chance (D ε : ℝ) := 1 - exp (-(ε/D))

theorem chance_nn (hd : 0 < D) (hp : 0 ≤ ε) : 0 ≤ chance D ε :=
  sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

theorem chance_one (D ε : ℝ) : chance D ε ≤ 1 := sub_le_self _ (exp_pos _).le

theorem chance_le (D ε : ℝ) : chance D ε ≤ ε/D := by
  unfold chance
  linarith [Real.add_one_le_exp (-(ε/D))]

variable [Fintype E]

def offered (H : E → Finset V) (L : Finset V) (u : E → Bool) :=
  univ.filter (fun e => H e ⊆ L ∧ u e = true)

def rest (H : E → Finset V) (L : Finset V) (u : E → Bool) :=
  L \ (offered H L u).biUnion H

@[simp] theorem offered_mem {x : E → Bool} :
    e ∈ offered H L x ↔ H e ⊆ L ∧ x e = true := by simp [offered]

theorem still_live (u : E → Bool) :
    S ⊆ rest H L u ↔ S ⊆ L ∧ ∀ e ∈ exposed H L S, u e = false := by
  constructor
  · intro hs
    refine ⟨hs.trans sdiff_subset,fun e he => ?_⟩
    obtain ⟨hl,v,hv,hv'⟩ := exposed_mem.mp he
    by_contra! h
    exact (mem_sdiff.mp (hs hv)).2
      (mem_biUnion.mpr ⟨e,offered_mem.mpr ⟨hl,by simpa using h⟩,hv'⟩)
  rintro ⟨hs,he⟩ v hv
  refine mem_sdiff.mpr ⟨hs hv,fun hu => ?_⟩
  obtain ⟨e,hx,hy⟩ := mem_biUnion.mp hu
  obtain ⟨hl,hz⟩ := offered_mem.mp hx
  have hh := he e (exposed_mem.mpr ⟨hl,v,hv,hy⟩)
  simp [hh] at hz

theorem exact_forecast (H : E → Finset V) (L S : Finset V) (D ε : ℝ) :
    mean (marks E (chance D ε)) (fun u => hit (S ⊆ rest H L u)) =
      forecast H D ε S L := by
  simp_rw [still_live,← hit_mul,mean_smul,fixed_bits]
  rw [forecast,mul_comm]
  simp only [coin,Bool.false_eq_true,ite_false,chance,sub_sub_cancel,
    ← Real.exp_nat_mul,mul_neg]
  ring_nf

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
