import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderDistance

/-!
# Exact rates on one directed cycle, including ties
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable (C : Cycle R) {j : ↥C.nodes → Y}

theorem Cycle.exact_rates {p : ↥C.nodes → ↥C.nodes → ℝ} (hp : Normal p)
    {r s : ℝ} (hr : Rate (cost (C.track id) p) r) (hs : Envelope (alpha (C.track id) p) s) :
    if 0 < ∑ i, p i (C.step i) then r = 1 ∧ s = C.nodes.card
    else r = C.nodes.card / ((C.nodes.card - 1 : ℕ) : ℝ) ∧ s = ((C.nodes.card - 1 : ℕ) : ℝ) := by
  split
  next h =>
    have hh (D : Cycle (C.track id)) : 0 < D.weight p :=
      h.trans_eq (C.only Function.injective_id D p).symm
    simpa only [Fintype.card_coe] using positive_rates hp hh hr hs
  next h =>
    have he (n) : alpha (C.track id) p n ≤ (C.nodes.card - 1)^n := by
      have hh := C.defect (j := id) (T := C.track id) Function.injective_id
        (fun _ => Or.inl rfl) (fun i => Or.inr ⟨i,rfl,rfl⟩) hp (le_of_not_gt h) n
      rwa [Fintype.card_coe] at hh
    have hu : s ≤ ((C.nodes.card - 1 : ℕ) : ℝ) :=
      root_upper hs.2.2 (by positivity) fun n _ => by exact_mod_cast he n
    have hb := product_rate hr hs
    rw [Fintype.card_coe] at hb
    have hc := C.path_rate p hr
    rw [mul_comm] at hc
    have hp : (0 : ℝ) < r := zero_lt_one.trans_le hr.1
    have hq : (0 : ℝ) < ((C.nodes.card - 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by have := C.two;omega)
    have hz := le_antisymm hu (le_of_mul_le_mul_left (hc.trans hb) hp)
    rw [hz] at hb
    exact ⟨(eq_div_iff hq.ne').mpr (le_antisymm hc hb),hz⟩
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
