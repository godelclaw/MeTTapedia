import Mettapedia.Combinatorics.WitnessRigidity.EdgeWidthLayer

/-!
# Every deletion of fewer than the history dimension leaves many edges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeWidth
open Matrix Finset Module
open scoped Classical

variable {K D X Y U V : Type*} [Field K] [Fintype D] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {b : ℕ}

noncomputable section

variable {F : D → X → Y → K} {P : D → U → K} {A : U → V → X → K} {Q : V → Y → K}
  {out : U → Finset V}

omit [Fintype X] [Fintype V] in
theorem deletion (h : Layer F P A Q out) (dim : Distance F b)
    (s : Finset U) (small : s.card < Fintype.card D) :
    b ≤ ∑ u ∈ sᶜ, (out u).card := by
  obtain ⟨l,a,p⟩ := eliminate P s small
  let W (u : U) := ∑ d, l d * P d u
  have g : mix F l = Matrix.of (fun x y =>
      ∑ u ∈ sᶜ, W u * ∑ v ∈ out u, A u v x * Q v y) := by
    ext x y
    rw [compose h,of_apply]
    symm
    apply sum_subset (subset_univ _)
    intro u _ v
    have d : u ∈ s := by simpa using v
    rw [show W u = 0 from p u d,zero_mul]
  have e := dim l a
  rw [g] at e
  exact e.trans (edge_rank W A Q out _)

omit [Fintype X] [Fintype V] in
theorem width (h : Layer F P A Q out) (dim : Distance F b) (pos : 0 < b) :
    Fintype.card D ≤ Fintype.card U := by
  by_contra! e
  have d := deletion h dim univ (by rw [card_univ]; exact e)
  simp at d
  omega

omit [Fintype X] [Fintype V] in
theorem minimal (h : Layer F P A Q out) (dim : Distance F b)
    (eq : Fintype.card D = Fintype.card U) (u : U) :
    b ≤ (out u).card := by
  have e : ({u}ᶜ : Finset U).card < Fintype.card D := by
    rw [card_compl,card_singleton,eq]
    have := Fintype.card_pos_iff.mpr (Nonempty.intro u)
    omega
  simpa using deletion h dim _ e

omit [Fintype X] [Fintype V] in
theorem total (h : Layer F P A Q out) (dim : Distance F b)
    (eq : Fintype.card D = Fintype.card U) :
    Fintype.card D * b ≤ ∑ u, (out u).card := by
  simpa [eq] using (sum_le_sum (s := univ) (fun u _ => minimal h dim eq u))

end

end Mettapedia.Combinatorics.WitnessRigidity.EdgeWidth
