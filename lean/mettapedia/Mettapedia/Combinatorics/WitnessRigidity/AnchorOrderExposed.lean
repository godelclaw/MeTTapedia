import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderBranch
import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderFace

/-!
# A common edge certificate for all cycles on a supporting line
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

def size (C : Cycle R) : ℝ := C.nodes.card

theorem size_pos (C : Cycle R) : 0 < size C := by
  unfold size
  exact_mod_cast card_pos.mpr C.alive

def tilt (p : X → X → ℝ) (z : ℝ) (i j : X) := if i = j then 0 else p i j - z

theorem tilted (C : Cycle R) (p : X → X → ℝ) (z : ℝ) :
    C.weight (tilt p z) = C.weight p - z * size C := by
  have he (i : ↥C.nodes) : tilt p z i (C.step i) = p i (C.step i) - z :=
    ite_eq_right (fun h => C.moves i (Subtype.ext h.symm))
  simp only [Cycle.weight,he,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe,size]
  rw [mul_comm z]

theorem exposed [Fintype X] (hc : Normal c) {t z : ℝ}
    (h : ∀ C : Cycle R, C.weight p ≤ t*C.weight c + z * size C) :
    ∃ B : X × X → Prop, ∀ C : Cycle R,
      Hits (totals R c) (totals R p) size t z C ↔ ∀ e ∈ support C, B e := by
  have hh (C : Cycle R) : C.weight (tilt p z) ≤ t*C.weight c := by
    rw [tilted]
    linarith [h C]
  have hn : Normal (tilt p z) := fun i => ite_eq_left rfl
  obtain ⟨f,hf⟩ := scalar hc hn hh
  refine ⟨fun e => tilt p z e.1 e.2 = adjust c t f e.1 e.2,fun C => ?_⟩
  rw [← tight hf C,tilted,sub_eq_iff_eq_add]
  rfl

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
