import Mettapedia.Combinatorics.WitnessRigidity.CommonItemExact

/-!
# Lifting an unambiguous disjunction with shared private inputs
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntervalBoxes
open Finset CommonItem
open scoped Classical

variable {I U V B : Type*} [Fintype I] [Fintype V] [Fintype B]

/-- Every accepting string belongs to exactly one cube. -/
def accepts (a : Option Bool) (v : Bool) : Prop := a = none ∨ a = some v

def fits (c : V → Option Bool) (y : V → Bool) : Prop := ∀ j, accepts (c j) (y j)

def DisjointCover (F : (V → Bool) → Prop) (C : B → V → Option Bool) : Prop :=
  (∀ y, F y ↔ ∃ b, fits (C b) y) ∧ (∀ y b d, fits (C b) y → fits (C d) y → b = d)

def literal (g : Input I U → V → Bool) (j : V) (a : Option Bool) (x : Input I U) :=
  accepts a (g x j)

/-- Intermediate bits may depend on all players and need not be independent.
Only the costs of their specified values enter the bound. -/
theorem lift [DecidableEq V] {F : (V → Bool) → Prop} {C : B → V → Option Bool}
    (h : DisjointCover F C) (g : Input I U → V → Bool) (n : B → V → ℕ)
    (test : ∀ b j, Count (literal g j (C b j)) True (n b j)) :
    Count (fun x => F (g x)) True (∑ b, ∏ j, n b j) := by
  unfold Count at test
  choose L cov uniq using test
  let T := Σ b, ∀ j, Fin (n b j)
  let A : T → I → Letter U → Prop := fun z i u => ∀ j, L z.1 j (z.2 j) i u
  have e : Fintype.card T = ∑ b, ∏ j, n b j := by
    simp [T,Fintype.card_sigma,Fintype.card_pi]
  rw [← e]
  have ok {x : Input I U} (z : T) (hz : On A z x) : fits (C z.1) (g x) :=
    fun j => ((cov z.1 j).right x (live_all _)).mpr ⟨z.2 j,mem_univ _,fun i => hz i j⟩
  have c : Covers (fun x => F (g x)) univ univ A := by
    constructor
    intro x hx
    rw [h.1]
    constructor
    · rintro ⟨b,hb⟩
      choose w _ hw using fun j => ((cov b j).right x hx).mp (hb j)
      exact ⟨⟨b,w⟩,mem_univ _,fun i j => hw j i⟩
    rintro ⟨z,_,hz⟩
    exact ⟨z.1,ok z hz⟩
  refine label c (fun _ => ⟨c,?_⟩)
  rintro x hx ⟨b,w⟩ _ ⟨d,y⟩ _ hb hd
  have a : b = d := h.2 _ _ _ (ok ⟨b,w⟩ hb) (ok ⟨d,y⟩ hd)
  subst d
  have wy : w = y := by
    funext j
    exact (uniq b j trivial).unique x hx _ (mem_univ _) _ (mem_univ _)
      (fun i => hb i j) (fun i => hd i j)
  rw [wy]

end Mettapedia.Combinatorics.WitnessRigidity.IntervalBoxes
