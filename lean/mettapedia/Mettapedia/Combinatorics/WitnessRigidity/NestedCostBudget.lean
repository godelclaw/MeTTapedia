import Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCostSharp

/-!
# Cutting a circuit at a negation without duplicating its prefix
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.NestedCost
open Finset InversionBatches SharedNot GateBudget DisjunctionCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U : Pool X} {p q r f : X → Bool} {k a b s t i j n m : ℕ}

def Budget (S : Pool X) (f : X → Bool) (k s : ℕ) :=
  ∃ i j, i ≤ k ∧ j ≤ s ∧ Cost S f i j

theorem Budget.relax (h : Budget S f k s) (hk : k ≤ i) (hs : s ≤ j) :
    Budget S f i j := by
  obtain ⟨_,_,hi,hj,hc⟩ := h
  exact ⟨_,_,hi.trans hk,hj.trans hs,hc⟩

theorem after (h : Builds (start S) U 0 a) : start U = U := by
  apply union_eq_left.mpr
  exact fun _ hp => h.sub (mem_union_right _ hp)

theorem prepend (h : Builds (start S) U 0 a) (hp : p ∈ U) (op : Bool)
    (hc : Budget U q 0 b) : Budget S (binary op p q) 0 (a+b+1) := by
  obtain ⟨i,j,hi,hj,T,ht,hq⟩ := hc
  obtain rfl := Nat.eq_zero_of_le_zero hi
  rw [after h] at ht
  have he : Builds T (insert (binary op p q) T) 0 1 :=
    .bin op (ht.sub hp) hq (.stop _)
  exact ⟨0,a+j+1,le_rfl,by omega,_,(h.chain ht).chain he,mem_insert_self _ _⟩

def setBit (d : Bool) (x : X) := (x,d)

theorem set_pull (d : Bool) (U : Pool X) : pull (setBit d) (exposed U) ⊆ start U := by
  intro v hv
  rcases mem_union.mp hv with hv|hv
  · obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    rcases mem_insert.mp hw with rfl|hw
    · exact mem_union_right _ (constant_iff.mp (by rintro ⟨_,_,h⟩; exact h rfl))
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    exact mem_union_left _ hp
  exact mem_union_right _ hv

theorem branch {T' : Pool (X × Bool)} (h : Builds (exposed U) T' i b) {w : X × Bool → Bool} (hw : w ∈ T')
    (d : Bool) : Budget U (w ∘ setBit d) i b := by
  obtain ⟨_,_,hl,hj,hg,_⟩ := h.transfer (setBit d)
  obtain ⟨_,hv,he⟩ := hg.enlarge (set_pull d U)
  exact ⟨_,_,hl,hj,_,hv,he (pull_wire _ hw)⟩

theorem split_gate (hp : p ∈ U) (g : Builds (insert (GateBudget.flip p) U) T i b)
    (hf : f ∈ T) : ∃ l r, Budget U l i b ∧ Budget U r i b ∧
      ∀ x, f x = if p x then r x else l x := by
  obtain ⟨_,w,hb,hw,_,he⟩ := detach (.stop U) hp g hf
  rw [Nat.zero_add] at hb
  refine ⟨_,_,branch hb hw true,branch hb hw false,?_⟩
  intro x
  rw [← he]
  cases hx : p x <;> simp [honest,setBit,hx]

end

end Mettapedia.Combinatorics.WitnessRigidity.NestedCost
