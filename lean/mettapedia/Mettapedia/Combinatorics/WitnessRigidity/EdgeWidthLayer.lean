import Mettapedia.Combinatorics.WitnessRigidity.EdgeWidthTests

/-!
# The cost of a single transition with shared vertices and arbitrary linear labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeWidth
open Matrix Finset Module
open scoped Classical

variable {K D X Y U V : Type*} [Field K] [Fintype D] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {b : ℕ}

noncomputable section

variable {F : D → X → Y → K} {P : D → U → K} {A : U → V → X → K} {Q : V → Y → K}
  {out : U → Finset V}

def Layer (F : D → X → Y → K) (P : D → U → K) (A : U → V → X → K)
    (Q : V → Y → K) (out : U → Finset V) :=
  ∀ d x y, F d x y = ∑ u, P d u * ∑ v ∈ out u, A u v x * Q v y

omit [Fintype X] [Fintype Y] [Fintype V] in
theorem compose (h : Layer F P A Q out) (l : D → K) (x : X) (y : Y) :
    mix F l x y = ∑ u, (∑ d, l d * P d u) * ∑ v ∈ out u, A u v x * Q v y := by
  rw [mix,of_apply]
  unfold Layer at h
  simp_rw [h,mul_sum,← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => by rw [sum_comm]; simp_rw [sum_mul]

omit [Fintype X] [Fintype V] [Fintype U] in
theorem edge_rank (W : U → K) (A : U → V → X → K) (Q : V → Y → K)
    (out : U → Finset V) (s : Finset U) :
    (Matrix.of fun x y => ∑ u ∈ s, W u * ∑ v ∈ out u, A u v x * Q v y).rank ≤
      ∑ u ∈ s, (out u).card := by
  let Z := s.sigma out
  let L : Matrix X Z K := Matrix.of fun x z => W z.val.1 * A z.val.1 z.val.2 x
  let R : Matrix Z Y K := Matrix.of fun z y => Q z.val.2 y
  have e : (Matrix.of fun x y => ∑ u ∈ s, W u * ∑ v ∈ out u, A u v x * Q v y) =
      L * R := by
    ext x y
    rw [Matrix.of_apply,Matrix.mul_apply]
    let a (z : Σ _ : U, V) := W z.1 * A z.1 z.2 x * Q z.2 y
    change _ = ∑ z : Z, a z.val
    rw [sum_coe_sort,show Z = s.sigma out from rfl,sum_sigma]
    simp only [a,mul_sum,mul_assoc]
  rw [e]
  apply (rank_mul_le_left _ _).trans
  simpa only [Fintype.card_coe,Z,card_sigma] using L.rank_le_card_width

end

end Mettapedia.Combinatorics.WitnessRigidity.EdgeWidth
