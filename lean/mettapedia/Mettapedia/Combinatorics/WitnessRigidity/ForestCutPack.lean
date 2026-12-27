import Mettapedia.Combinatorics.WitnessRigidity.ForestCutLeaf

/-!
# Two choices at each site of a forest
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ForestCut
open Finset DynamicCover Profile Priced SpokeFit MenuForce BinaryGrid
open scoped Classical

variable {V : Type*} {E : V → V → Prop} {s t : Finset V} {v : V}

theorem both {x y : V → Colour} {a b : Colour} (fresh : v ∉ s) :
    Avoid (Function.update y v a) (Function.update x v b) (insert v s) ↔
      Avoid y x s ∧ a ≠ b := by
  have ne (i) (hi : i ∈ s) : i ≠ v := fun eq => fresh (eq ▸ hi)
  constructor
  · intro h
    refine ⟨?_,by simpa using h _ (mem_insert_self _ _)⟩
    intro i hi
    simpa [Function.update_of_ne (ne i hi)] using h i (mem_insert_of_mem hi)
  rintro ⟨h,diff⟩ i hi
  rcases mem_insert.mp hi with rfl | h1
  · simp [diff]
  rw [Function.update_of_ne (ne i h1),Function.update_of_ne (ne i h1)]
  exact h i h1

theorem twin (c : Colour) (i j : Bool) : shade c j ≠ shade c (!i) ↔ i = j := by
  rw [Ne, (shade_inj _).eq_iff]
  cases i <;> cases j <;> decide

theorem Pack.grow (P : Pack E s) (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
    (fresh : v ∉ s) (leaf : Leaf E s v) : Nonempty (Pack E (insert v s)) := by
  choose c hc using fun i => leaf.choose (P.word i)
  refine ⟨{
    I := P.I × Bool
    fi := inferInstance
    size := by rw [Fintype.card_prod,P.size,Fintype.card_bool,card_insert_of_notMem fresh,pow_succ]
    word := fun i => Function.update (P.word i.1) v (shade (c i.1) i.2)
    test := fun i => Function.update (P.test i.1) v (shade (c i.1) (!i.2))
    legal := fun i => Leaf.extend sym irr fresh (hc _) (P.legal _) _
    diag := ?_ }⟩
  rintro ⟨i,u⟩ ⟨j,w⟩
  simp only [both fresh,P.diag,Prod.mk.injEq]
  by_cases e : i = j
  · subst j
    rw [twin]
  simp [e]

theorem Forest.pack (h : Forest E) (sym : Std.Symm E) (irr : ∀ i, ¬E i i)
    (s : Finset V) : Nonempty (Pack E s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ne
    · exact ⟨empty E⟩
    obtain ⟨v,hv,leaf⟩ := h s ne
    obtain ⟨P⟩ := ih (s.erase v) (erase_ssubset hv)
    have step := P.grow sym irr (notMem_erase v s)
      (fun i hi ei j hj ej => leaf i (mem_erase.mp hi).2 ei j (mem_erase.mp hj).2 ej)
    rwa [insert_erase hv] at step

end Mettapedia.Combinatorics.WitnessRigidity.ForestCut
