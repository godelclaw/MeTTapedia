import Mettapedia.Combinatorics.WitnessRigidity.NibbleMeans

/-!
# Regular uniform multihypergraphs with bounded pair degrees
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


variable [Fintype E]

def star (H : E → Finset V) (v : V) := univ.filter (fun e => v ∈ H e)

@[simp] theorem star_mem : e ∈ star H v ↔ v ∈ H e := by simp [star]

/-- Edges are indexed, so parallel copies are allowed. The codegree
parameter is a fraction of the common degree. -/
structure Regular (H : E → Finset V) (k : ℕ) (D δ : ℝ) : Prop where
  size : 0 < k
  pos : 0 < D
  nn : 0 ≤ δ
  width : ∀ e, (H e).card = k
  degree : ∀ v, ((star H v).card : ℝ) = D
  pair : ∀ v u, v ≠ u → ((star H v ∩ star H u).card : ℝ) ≤ δ*D

def touching (H : E → Finset V) (S : Finset V) := S.biUnion (star H)

theorem touch_mem : e ∈ touching H S ↔ ∃ v ∈ S, v ∈ H e := by simp [touching]

theorem Regular.extra (g : Regular H k D δ) (hv : v ∉ S) :
    ((star H v ∩ touching H S).card : ℝ) ≤ S.card*(δ*D) := by
  have hh : star H v ∩ touching H S ⊆ S.biUnion (fun u => star H v ∩ star H u) := by
    intro e he
    obtain ⟨he,h⟩ := mem_inter.mp he
    obtain ⟨u,hu,hu'⟩ := touch_mem.mp h
    exact mem_biUnion.mpr ⟨u,hu,mem_inter.mpr ⟨he,star_mem.mpr hu'⟩⟩
  apply (Nat.cast_le (α := ℝ) |>.mpr
    ((card_le_card hh).trans (card_biUnion_le ..))).trans
  rw [Nat.cast_sum]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := S) fun u hu =>
    g.pair v u (by rintro rfl; exact hv hu)

theorem Regular.rare (g : Regular H k D δ) (v : V) (e : E) :
    ∑ f ∈ star H v, hit (f ∈ touching H ((H e).erase v)) ≤ k*(δ*D) := by
  have hh := g.extra (notMem_erase v (H e))
  have he : star H v ∩ touching H ((H e).erase v) =
      (star H v).filter (· ∈ touching H ((H e).erase v)) := by ext; simp
  rw [he,card_filter] at hh
  push_cast at hh
  refine le_trans (le_trans ?_ hh) ?_
  · apply sum_le_sum
    intro f _
    by_cases hy : f ∈ touching H ((H e).erase v) <;> simp [hy,hit]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_erase_le ..).trans_eq (g.width e))
    (mul_nonneg g.nn g.pos.le)

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
