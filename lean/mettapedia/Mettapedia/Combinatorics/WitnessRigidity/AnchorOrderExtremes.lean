import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderCirculation

/-!
# The two uniform cycle conditions and their implications for repeated menus
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable [Fintype X]

theorem positive_count (hc : Normal c) (hp : ∀ C : Cycle R, 0 < C.weight c) (n : ℕ) :
    cost R c n ≤ (n+1)^Fintype.card X := by
  have hh : Proper (Dangerous R c (Fin n)) profile :=
    fun x y h he => by
      by_contra hn
      exact (Balanced.positive hc hp (profile_eq.mp he) h.1 hn).not_ge h.2
  simpa [cost] using upper hh

theorem positive_rates (hc : Normal c) (hp : ∀ C : Cycle R, 0 < C.weight c)
    {r s : ℝ} (hr : Rate (cost R c) r) (hs : Envelope (alpha R c) s) :
    r = 1 ∧ s = Fintype.card X := by
  have he : r = 1 := by
    refine le_antisymm ?_ hr.1
    apply remove_poly zero_le_one 1 (Fintype.card X)
    intro n _
    simp only [Nat.cast_one,one_mul,one_pow,mul_one]
    exact (hr.2.1 _).trans (by exact_mod_cast positive_count hc hp n)
  refine ⟨he,le_antisymm ?_ ?_⟩
  · exact root_upper hs.2.2 (by positivity)
      (fun n _ => by exact_mod_cast alpha_le R c n)
  simpa only [he,one_mul] using product_rate hr hs

theorem nonpositive_rates (hc : Normal c) (hp : ∀ C : Cycle R, C.weight c ≤ 0)
    {r s u v : ℝ} (hr : Rate (cost R c) r) (hs : Rate (cost R (fun _ _ => 0)) s)
    (hu : Envelope (alpha R c) u) (hv : Envelope (alpha R (fun _ _ => 0)) v) :
    r = s ∧ u = v := by
  have h : Refines R c R (fun _ _ => 0) :=
    fun _ _ _ _ hh => ⟨hh.1,by simp [bill]⟩
  have h' : Refines R (fun _ _ => 0) R c :=
    fun _ _ _ hb hh => ⟨hh.1,hb.nonpositive hc hp hh.1⟩
  have hl := h.rates (fun _ => rfl) hr hs hu hv
  have hg := h'.rates hc hs hr hv hu
  exact ⟨le_antisymm hl.1 hg.1,le_antisymm hg.2 hl.2⟩
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
