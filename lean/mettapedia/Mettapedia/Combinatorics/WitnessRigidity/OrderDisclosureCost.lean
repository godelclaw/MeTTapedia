import Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosureCount

/-!
# Optimal product of disclosed states and the exponential test budget
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
open Finset DecisionObserver ObserverDensity
open scoped Classical

variable {I : Type*} [Fintype I]

noncomputable section

variable {X Z : Type*} [Fintype X] [Fintype Z]
  {B : X → (I → ℝ) → Prop} {L : Finset ℕ} {k : ℕ}

def records (B : X → (I → ℝ) → Prop) (T : Finset X) :=
  T.image (fun x => shapes (B x))

omit [Fintype X] in
theorem shared_cost (hs : ∀ x, Stable (B x))
    (ht : ∀ x, Transversal card L (shapes (B x))) (T : Finset X)
    {F : Finset (I → ℝ)} (hF : Menu (pool B T) F) :
    (records B T).card * 2 ^ L.card ≤ 2 ^ F.card := by
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (lower (stable_pool hs T) hF))
  apply alternatives (f := card)
  · intro U hU
    obtain ⟨x,_,rfl⟩ := mem_image.mp hU
    exact ht x
  intro U hU
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hU
  rw [OrderDisclosure.union]
  exact fun _ hy => mem_biUnion.mpr ⟨x,hx,hy⟩

theorem advice (hs : ∀ x, Stable (B x))
    (ht : ∀ x, Transversal card L (shapes (B x)))
    (T : Z → Finset X) (F : Z → Finset (I → ℝ))
    (hT : ∀ x, ∃ z, x ∈ T z)
    (hF : ∀ z, Menu (pool B (T z)) (F z)) (hk : ∀ z, (F z).card ≤ k) :
    (records B univ).card * 2 ^ L.card ≤ Fintype.card Z * 2 ^ k := by
  have hh : records B univ ⊆ univ.biUnion (fun z => records B (T z)) := by
    intro U hU
    obtain ⟨x,_,rfl⟩ := mem_image.mp hU
    obtain ⟨z,hz⟩ := hT x
    exact mem_biUnion.mpr ⟨z,mem_univ _,mem_image_of_mem _ hz⟩
  apply le_trans (Nat.mul_le_mul_right _ ((card_le_card hh).trans card_biUnion_le))
  rw [sum_mul]
  calc
    _ ≤ ∑ _ : Z, 2 ^ k := sum_le_sum fun z _ =>
      (shared_cost hs ht (T z) (hF z)).trans (Nat.pow_le_pow_right (by decide) (hk z))
    _ = _ := by simp

theorem attainable (hs : ∀ x, Stable (B x))
    (ht : ∀ x, Transversal card L (shapes (B x))) :
    ∃ (T : ↥(records B univ) → Finset X) (F : ↥(records B univ) → Finset (I → ℝ)),
      (∀ x, ∃ z, x ∈ T z) ∧ (∀ z, Menu (pool B (T z)) (F z)) ∧
        ∀ z, (F z).card = L.card := by
  let T (z : ↥(records B univ)) := univ.filter (fun x => shapes (B x) = z.val)
  refine ⟨T,fun z => menu (pool B (T z)),?_,fun _ => upper _,?_⟩
  · intro x
    exact ⟨⟨shapes (B x),mem_image_of_mem _ (mem_univ x)⟩,by simp [T]⟩
  intro z
  obtain ⟨x,_,hx⟩ := mem_image.mp z.property
  have he : shapes (pool B (T z)) = z.val := by
    rw [OrderDisclosure.union]
    ext s
    rw [mem_biUnion]
    refine ⟨?_,fun h => ⟨x,by simp [T,hx],by rwa [hx]⟩⟩
    rintro ⟨u,hu,hh⟩
    rwa [← (mem_filter.mp hu).2]
  rw [exact_size _ (stable_pool hs (T z)),he,← hx]
  exact (ht x).size

end

end Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
