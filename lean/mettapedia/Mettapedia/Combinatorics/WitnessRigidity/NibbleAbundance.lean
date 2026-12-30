import Mettapedia.Combinatorics.WitnessRigidity.NibbleDuration

/-!
# Counting almost perfect matchings uniformly in the size of the hypergraph
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


/-- The lower bound is uniform in the degree, vertex count and index set.
Here b is a threshold on the ratio of pair degree to degree. -/
def Abundant (k : ℕ) (η b : ℝ) :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {H : E → Finset V} {D δ : ℝ} {l : ℕ},
    Regular H k D δ → 0 < Fintype.card V → δ < b →
    (k:ℝ)*l ≤ (1-η)*Fintype.card V →
    (D*(η/8)^k)^l / 2 ≤ ((choices H l).card:ℝ)

theorem many (hk : 0 < k) (hp : 0 < η) : ∃ b : ℝ, 0 < b ∧ Abundant k η b := by
  obtain ⟨b,t,ε,hb,ht,he,hd,hm⟩ := parameters hk hp
  refine ⟨b,hb,?_⟩
  intro V E _ _ H D δ l g hn hδ hl
  have hh := g.count hn hp he ht (hm δ g.nn hδ) hl
  rwa [hd,duration,one_div,div_inv_eq_mul] at hh

def length (k n : ℕ) (η : ℝ) := ⌊(1-η)*n/k⌋₊

theorem length_le (hk : 0 < k) (hn : η ≤ 1) (n : ℕ) :
    (k:ℝ)*length k n η ≤ (1-η)*n := by
  rw [mul_comm,← le_div_iff₀ (by positivity : 0 < (k:ℝ))]
  have hh := sub_nonneg.mpr hn
  exact Nat.floor_le (by positivity)

variable [Fintype V] [Fintype E]

theorem Abundant.exists_matching (h : Abundant k η b) (hp : 0 < η)
    (g : Regular H k D δ) (hn : 0 < Fintype.card V) (hδ : δ < b)
    (hl : (k:ℝ)*l ≤ (1-η)*Fintype.card V) :
    ∃ R : Finset E, Matching H R ∧ R.card = l := by
  have hd := g.pos
  have hh : 0 < ((choices H l).card:ℝ) :=
    lt_of_lt_of_le (by positivity) (h g hn hδ hl)
  obtain ⟨R,hR⟩ := card_pos.mp (by exact_mod_cast hh : 0 < (choices H l).card)
  exact ⟨R,choices_mem.mp hR⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
