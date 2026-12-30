import Mettapedia.Combinatorics.WitnessRigidity.NibbleSurvival

/-!
# A uniform bound on the exceptional contributions inside a star
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


variable [Fintype E] [Fintype X]


omit [Fintype E] [Fintype X] in
theorem abs_atom (ha : 0 ≤ a) (ha' : a ≤ 1) (S L : Finset V) :
    |atom S L a| ≤ 1 := by
  unfold atom
  rw [abs_le]
  constructor <;> linarith [hit_nonneg (S ⊆ L),hit_le (S ⊆ L)]

omit [Fintype X] in
theorem Regular.link_size (g : Regular H k D δ) (he : e ∈ star H v) :
    ((H e).erase v).card = k-1 := by rw [card_erase_of_mem (star_mem.mp he),g.width]

def edgeError (k : ℕ) (h : ℝ) (H : E → Finset V) (v : V) (e : E) (L : Finset V) :=
  atom ((H e).erase v) L (h^(k-1))

theorem Accurate.pair (r : Accurate μ F k h ρ) (g : Regular H k D δ)
    (he : e ∈ star H v) (hf : f ∈ star H v) :
    mean μ (fun i => edgeError k h H v e (F i) * edgeError k h H v f (F i)) ≤
      3*ρ + hit (f ∈ touching H ((H e).erase v)) := by
  by_cases ht : f ∈ touching H ((H e).erase v)
  · rw [hit_true ht]
    apply mean_le r.dist
    intro i _
    have hh := abs_atom (V := V) (pow_nonneg r.lo (k-1)) (pow_le_one₀ r.lo r.hi)
    unfold edgeError
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_one₀ (hh _ _) (abs_nonneg _) (hh _ _)).trans (by linarith [r.nn])
  rw [hit_false ht,add_zero]
  apply r.centered (g.link_size he) (g.link_size hf)
  exact disjoint_left.mpr fun x hx hy =>
    ht (touch_mem.mpr ⟨x,hx,mem_of_mem_erase hy⟩)

theorem Accurate.star_bound (r : Accurate μ F k h ρ) (g : Regular H k D δ)
    (he : e ∈ star H v) :
    ∑ f ∈ star H v, mean μ (fun i => edgeError k h H v e (F i) * edgeError k h H v f (F i)) ≤
      D * (3*ρ + k*δ) := by
  apply (sum_le_sum (s := star H v) fun _ hf => r.pair g he hf).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,g.degree]
  linarith [g.rare v e]

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
