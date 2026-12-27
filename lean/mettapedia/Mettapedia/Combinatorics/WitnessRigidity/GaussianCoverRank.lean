import Mettapedia.Combinatorics.WitnessRigidity.GaussianCoverView

/-!
# Four classes of rank at most two on the full rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianCover
open AddMonoidAlgebra GaussianTerm GaussianStar Finset
open scoped Classical

variable {K R : Type*} [Field K] [Finite R] {M : Matrix R Col K}
  {c : Col → P} {b : Chart c} {y : R → Col → Term} {φ : Term →* K}

theorem group_rows {T : Finset Idx} {U : Finset Row}
    (a : Representation M y φ b) (distinct : Laurent.Distinct M id) (rank : M.rank ≤ 3)
    (all : ∀ r, (∃ i ∈ T, Hits (b.view (y r)) i) ∨ b.view (y r) ∈ U)
    (room : 2*T.card + U.card ≤ 8) : Laurent.Partition M 2 4 := by
  let n := 4-T.card
  have count : Fintype.card ↥U ≤ Fintype.card (Fin n × Fin 2) := by
    simp [n]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le count
  let sides (k : T) : Set R := {r | Hits (b.view (y r)) k}
  let pairs (j : Fin n) : Set R :=
    {r | ∃ u : U, b.view (y r) = u.val ∧ (e u).1 = j}
  apply Laurent.partition_of_cover (Sum.elim sides pairs)
  · intro r
    rcases all r with ⟨i,p,q⟩ | h
    · exact ⟨.inl ⟨i,p⟩,q⟩
    exact ⟨.inr (e ⟨_,h⟩).1,⟨_,h⟩,rfl,rfl⟩
  · rintro (k | j)
    · exact a.hit distinct rank k.val
    change Laurent.height M (pairs j) ≤ 2
    have p (r : pairs j) : ∃ u : U, b.view (y r.val) = u.val ∧ (e u).1 = j := r.property
    choose u h g using p
    have r := Laurent.ray_bound (M := M) (pairs j) (fun r => (e (u r)).2)
    rw [Fintype.card_fin] at r
    apply r
    intro x z same
    have t := e.injective (Prod.ext ((g x).trans (g z).symm) same)
    exact a.ray ((h x).trans (t ▸ (h z).symm))
  simp [n]
  omega

theorem four_classes (p : ∀ j, c j ≠ 0)
    (entry : ∀ r j, M r j = φ (y r j)) (law : ∀ r, ∑ j, c j*(y r j).pol = 0)
    (distinct : Laurent.Distinct M id) (rank : M.rank ≤ 3) : Laurent.Partition M 2 4 := by
  let _ := Fintype.ofFinite R
  obtain ⟨w⟩ := chart p
  let S := univ.image (fun r => w.view (y r))
  have ok : ∀ u ∈ S, w.frame.Solves u := by
    intro u h
    obtain ⟨r,_,rfl⟩ := mem_image.mp h
    exact w.solves _ (law r)
  obtain ⟨T,U,h,l⟩ := cover ok
  have r : Representation M y φ w := ⟨entry,law⟩
  exact group_rows r distinct rank (fun i => h _ (mem_image_of_mem _ (mem_univ i))) l

end Mettapedia.Combinatorics.WitnessRigidity.GaussianCover
