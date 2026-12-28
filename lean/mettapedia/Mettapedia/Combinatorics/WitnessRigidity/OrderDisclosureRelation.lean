import Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosureBasis

/-!
# Forgetting order information takes the union of visible threshold sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
open Finset DecisionObserver ObserverDensity
open scoped Classical

variable {I : Type*} [Fintype I]

noncomputable section

def Respects (r : I → I → Prop) (ε : I → ℝ) :=
  ∀ i j, r i j → ε i ≤ ε j

def Ideal (r : I → I → Prop) (s : Finset I) :=
  ∀ i j, r i j → j ∈ s → i ∈ s

variable {ε : I → ℝ} {F : Finset (I → ℝ)} {s t : Finset I}
  {R : (I → ℝ) → Prop}

omit [Fintype I] in
theorem respects_split {r : I → I → Prop} (h : Ideal r s) {a b : ℝ} (hab : a ≤ b) :
    Respects r (splitAt s a b) := by
  intro i j hij
  unfold splitAt
  have hh := h i j hij
  split_ifs <;> first | exact hab | exact le_rfl | exact (by grind)

theorem down {r : I → I → Prop} (h : Respects r ε) (u : ℝ) : Ideal r (below ε u) := by
  intro i j hij hj
  exact mem_filter.mpr ⟨mem_univ _,(h i j hij).trans_lt (mem_filter.mp hj).2⟩

theorem stable (r : I → I → Prop) : Stable (Respects r) :=
  fun _ h _ u _ _ _ hab => respects_split (down h u) hab.le

theorem ideal_iff (r : I → I → Prop) :
    Visible (Respects r) s ↔ 1 < s.card ∧ Ideal r s := by
  constructor
  · rintro ⟨hs,ε,h,_,u,rfl⟩
    exact ⟨hs,down h u⟩
  rintro ⟨hs,h⟩
  refine ⟨hs,splitAt s 0 1,respects_split h zero_le_one,?_,1,?_⟩
  · intro i
    unfold splitAt
    split <;> simp
  ext i
  simp only [below,mem_filter,mem_univ,true_and]
  by_cases hi : i ∈ s <;> simp [splitAt,hi]

variable {X : Type*} {B : X → (I → ℝ) → Prop}

def pool (B : X → (I → ℝ) → Prop) (T : Finset X) (ε : I → ℝ) :=
  ∃ x ∈ T, B x ε

theorem stable_pool (h : ∀ x, Stable (B x)) (T : Finset X) : Stable (pool B T) := by
  rintro ε ⟨x,hx,he⟩ hε u a b ha hb
  exact ⟨x,hx,h x ε he hε u a b ha hb⟩

theorem union (B : X → (I → ℝ) → Prop) (T : Finset X) :
    shapes (pool B T) = T.biUnion (fun x => shapes (B x)) := by
  ext s
  simp only [shapes,mem_filter,mem_univ,true_and,mem_biUnion,Visible,pool]
  constructor
  · rintro ⟨hs,ε,⟨x,hx,he⟩,hp,hu⟩
    exact ⟨x,hx,hs,ε,he,hp,hu⟩
  rintro ⟨x,hx,hs,ε,he,hp,hu⟩
  exact ⟨hs,ε,⟨x,hx,he⟩,hp,hu⟩

theorem pool_menu (T : Finset X) :
    Menu (pool B T) F ↔ (∀ p ∈ F, ∀ i, 0 ≤ p i) ∧ ∀ x ∈ T, Decides (B x) F := by
  refine ⟨fun h => ⟨h.1,fun x hx ε he => h.2 ε ⟨x,hx,he⟩⟩,?_⟩
  rintro ⟨hf,h⟩
  refine ⟨hf,?_⟩
  rintro ε ⟨x,hx,he⟩
  exact h x hx ε he

end

end Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
