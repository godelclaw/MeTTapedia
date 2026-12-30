import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderDual

/-!
# Equality of the total forces equality on every edge of a cycle
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

variable {C D : Cycle R} {t : ℝ} {f : X → ℝ}

def arc (C : Cycle R) (i : ↥C.nodes) : X × X := (i,C.step i)

def support (C : Cycle R) := univ.image (arc C)

theorem injective (C : Cycle R) : Function.Injective (arc C) :=
  fun _ _ h => Subtype.ext (congrArg Prod.fst h)

theorem length (C : Cycle R) : (support C).card = C.nodes.card := by
  rw [support,card_image_of_injective _ (injective C),card_univ,Fintype.card_coe]

theorem supported (C : Cycle R) (i : ↥C.nodes) : arc C i ∈ support C :=
  mem_image_of_mem _ (mem_univ i)

theorem allowed {e : X × X} (h : e ∈ support C) : R e.1 e.2 ∧ e.1 ≠ e.2 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact ⟨C.edge i,fun he => C.moves i (Subtype.ext he.symm)⟩

theorem over_edges (C : Cycle R) (c : X → X → ℝ) :
    C.weight c = ∑ e ∈ support C, c e.1 e.2 := by
  rw [support,sum_image (injective C).injOn]
  rfl

theorem adjusted (C : Cycle R) (c : X → X → ℝ) (t : ℝ) (f : X → ℝ) :
    C.weight (adjust c t f) = t*C.weight c := by
  simp only [Cycle.weight,adjust,sum_add_distrib,sum_sub_distrib,mul_sum]
  have h := Equiv.sum_comp C.step (fun i => f i.val)
  rw [h,sub_self,add_zero]

theorem tight (h : ∀ i j, R i j → p i j ≤ adjust c t f i j) (C : Cycle R) :
    C.weight p = t*C.weight c ↔ ∀ e ∈ support C, p e.1 e.2 = adjust c t f e.1 e.2 := by
  rw [← adjusted C c t f,over_edges,over_edges]
  exact sum_eq_sum_iff_of_le (fun e he => h e.1 e.2 (allowed he).1)

theorem quotient (h : ∀ i j, R i j → p i j ≤ adjust c t f i j) (C : Cycle R) :
    C.weight p ≤ t*C.weight c := by
  rw [← adjusted C c t f,over_edges,over_edges]
  exact sum_le_sum fun e he => h e.1 e.2 (allowed he).1

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
