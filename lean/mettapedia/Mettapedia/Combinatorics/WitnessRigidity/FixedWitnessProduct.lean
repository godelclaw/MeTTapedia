import Mettapedia.Combinatorics.WitnessRigidity.FixedWitnessMinimax

/-!
# The option to wait has additive value on independent products
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
open Finset Priced
open scoped Classical

variable {W X : Type*} {R : W → X → Prop} {p : W → X → ℝ}
  {w v : W} {s d t : Finset W} {u : W → ℝ} {x : X} {ε : ℝ}
variable [Fintype X] [Nonempty X]
variable {V Y : Type*} [Fintype Y] [Nonempty Y] {e : Finset V}

noncomputable def tensor (p : W → X → ℝ) (q : V → Y → ℝ)
    (a : W × V) (x : X × Y) := p a.1 x.1 + q a.2 x.2

omit [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] in
theorem gap_tensor (p : W → X → ℝ) (q : V → Y → ℝ) (a b : W × V) (z : X × Y) :
    gap (tensor p q) a b z = gap p a.1 b.1 z.1 + gap q a.2 b.2 z.2 := by
  simp only [gap,tensor]
  ring

theorem excess_tensor (p : W → X → ℝ) (q : V → Y → ℝ) (a b : W × V) :
    excess (tensor p q) b a = excess p b.1 a.1 + excess q b.2 a.2 := by
  apply le_antisymm
  · apply excess_le.mpr
    intro z
    rw [gap_tensor]
    exact add_le_add (gap_le ..) (gap_le ..)
  obtain ⟨x,h⟩ := excess_at p a.1 b.1
  obtain ⟨y,k⟩ := excess_at q a.2 b.2
  rw [h,k]
  simpa only [gap_tensor] using gap_le (tensor p q) a b (x,y)

theorem loss_tensor (p : W → X → ℝ) (q : V → Y → ℝ) (a b : W × V) (z : X × Y) :
    loss (tensor p q) a b z = loss p a.1 b.1 z.1 + loss q a.2 b.2 z.2 := by
  simp only [loss,excess_tensor,gap_tensor]
  ring

theorem penalty_tensor (p : W → X → ℝ) (q : V → Y → ℝ) (a : W × V)
    (nd : d.Nonempty) (ne : e.Nonempty) :
    penalty (tensor p q) a (nd.product ne) = penalty p a.1 nd + penalty q a.2 ne := by
  apply le_antisymm
  · obtain ⟨x,hx⟩ := (penalty_le (p := p) (w := a.1) nd).mp le_rfl
    obtain ⟨y,hy⟩ := (penalty_le (p := q) (w := a.2) ne).mp le_rfl
    apply (penalty_le _).mpr
    refine ⟨(x,y),fun b hb => ?_⟩
    rw [loss_tensor]
    exact add_le_add (hx _ (mem_product.mp hb).1) (hy _ (mem_product.mp hb).2)
  apply (le_penalty _).mpr
  intro z
  obtain ⟨i,hi,x⟩ := (le_penalty (p := p) (w := a.1) nd).mp le_rfl z.1
  obtain ⟨j,hj,y⟩ := (le_penalty (p := q) (w := a.2) ne).mp le_rfl z.2
  refine ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,?_⟩
  rw [loss_tensor]
  exact add_le_add x y

end Mettapedia.Combinatorics.WitnessRigidity.FixedWitness
