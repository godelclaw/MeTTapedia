import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderOddLower

/-!
# A bounded arithmetic search for the exact odd horizon
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Arithmetic

open Completion

variable {H L t l z x y u w : ℕ}

def options (t H : ℕ) :=
  insert t ((((range t) ×ˢ (range H)).filter (fun a =>
    0 < a.1 ∧ 0 < a.2 ∧ ((t-a.1)*H+a.2).Coprime (t*H-a.2))).image
    (fun a => a.1*a.2))

theorem options_iff {d : ℕ} : d ∈ options t H ↔ Candidate t H d := by
  simp only [options,mem_insert,mem_image,mem_filter,mem_product,mem_range,Candidate]
  constructor
  · rintro (he|⟨⟨l,z⟩,⟨⟨hl,hz⟩,ha,hb,hc⟩,he⟩)
    · exact .inl he
    exact .inr ⟨l,hl,z,hz,ha,hb,he.symm,hc⟩
  rintro (he|⟨l,hl,z,hz,ha,hb,he,hc⟩)
  · exact .inl he
  exact .inr ⟨⟨l,z⟩,⟨⟨hl,hz⟩,ha,hb,hc⟩,he.symm⟩

def compute (t H : ℕ) := (options t H).min' ⟨t,mem_insert_self _ _⟩

theorem correct (t H : ℕ) : compute t H = defect t H := by
  refine le_antisymm (min'_le _ _ (options_iff.mpr (attained t H))) ?_
  exact best (options_iff.mp (min'_mem _ _))

theorem exact (ht : 2 ≤ t) (hh : 2 ≤ H) :
    Optimal (2*t-1) H (2*t*t*H-compute t H) := by
  rw [correct]
  exact odd ht hh

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
