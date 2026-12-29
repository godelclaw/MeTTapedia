import Mettapedia.Combinatorics.WitnessRigidity.BoundedAvoid

/-!
# Bounded selective families with exact replication
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
open Finset CrossRead SkipHosts Isolation LabelCover
open scoped Classical

noncomputable section

variable {M B a d s j m : ℕ}

variable {Y : Type*}


abbrev Tests (B d : ℕ) := Fin (d+2) × Fin B

theorem family (Y : Type*) [Fintype Y] (hb : 0 < B) (hm : 0 < m)
    (hM : Fintype.card Y ≤ B*m) (ha : a ≤ B) (h : Enough (Fintype.card Y) B a d) :
    ∃ F : Tests B d → Finset Y, IsolatesSmall F a ∧ (∀ j, (F j).card ≤ m) ∧
      (∀ y i, ∃! j, y ∈ F (i,j)) ∧ ∀ y, (incident F y).card = d+2 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa [Seat] using hM : Fintype.card Y ≤ Fintype.card (Seat B m))
  obtain ⟨σ,hs⟩ := good_rounds e hb hm h ha
  let F (p : Tests B d) := block e (σ p.1) p.2
  refine ⟨F,hs,fun p => block_size _ _ _,?_,?_⟩
  · intro y i
    exact ⟨(σ i (e y)).1,mem_filter.mpr ⟨mem_univ _,rfl⟩,fun j hj => (mem_filter.mp hj).2.symm⟩
  intro y
  let f (i : Fin (d+2)) := (i,(σ i (e y)).1)
  have he : incident F y = univ.image f := by
    ext ⟨i,j⟩
    simp [F,mem_incident,block,f]
  have hi : Function.Injective f := fun _ _ he => congrArg Prod.fst he
  rw [he,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

theorem Enough.of_capacity (hM : M ≤ B*m) (h : (16*m)^2 * (2*a)^d ≤ B^d) :
    Enough M B a d := by
  unfold Enough
  calc
    _ ≤ (16*(B*m))^2 * (2*a)^d :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 hM) _)
    _ = (16*m)^2 * (2*a)^d * B^2 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ h).trans_eq (pow_add _ _ _).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
