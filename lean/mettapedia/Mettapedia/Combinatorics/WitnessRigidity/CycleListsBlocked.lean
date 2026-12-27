import Mettapedia.Combinatorics.WitnessRigidity.CycleListsArc

/-!
# Two failed continuations force each common list on the interval
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleLists
open Finset DynamicCover Profile MenuForce ForestCut
open scoped Classical

variable {V : Type*} {p q l t : List V} {u v w : V} {x y z : V → Colour}
variable {a b c d e : Colour}

theorem third (a b : Colour) : ∃ c : Colour, c ≠ a ∧ b ≠ c := by decide +revert

theorem remaining (ab : a ≠ b) (ac : a ≠ c) (bd : b ≠ d) (cd : c ≠ d) (bc : b ≠ c) :
    d = a := by decide +revert

theorem enter (x : V → Colour) (l : List V) (a d : Colour) :
    ∃ b, b ≠ a ∧ Can x b l d := by
  induction l generalizing a with
  | nil =>
    obtain ⟨b,hb,h⟩ := third a d
    exact ⟨b,hb,h.symm⟩
  | cons v l ih =>
    obtain ⟨c,hc,rest⟩ := ih (x v)
    obtain ⟨b,hb,ne⟩ := third a c
    exact ⟨b,hb,c,hc,ne.symm,rest⟩

theorem unrestricted (x : V → Colour) (v : V) (l : List V) (d : Colour) :
    Can x (x v) (v::l) d := by
  obtain ⟨c,ne,h⟩ := enter x l (x v) d
  exact ⟨c,ne,ne.symm,h⟩

theorem forced (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (same : ∀ i ∈ p, x i = z i)
    (left : ¬Can x b (p++q) d) (right : ¬Can z c (p++q) e) :
    ∀ i ∈ p, x i = a := by
  induction p generalizing b c with
  | nil => simp
  | cons v p ih =>
    have eq := same v List.mem_cons_self
    have bv : b ≠ x v := by
      rintro rfl
      exact left (unrestricted _ _ _ _)
    have cv : c ≠ z v := by
      rintro rfl
      exact right (unrestricted _ _ _ _)
    have xv := remaining ab ac bv (eq.symm ▸ cv : c ≠ x v) bc
    have zv := eq.symm.trans xv
    have rest := ih ac ab bc.symm (fun i hi => same i (by simp [hi]))
      (fun h => left ⟨c,by rwa [xv,ne_comm],bc,h⟩)
      (fun h => right ⟨b,by rwa [zv,ne_comm],bc.symm,h⟩)
    exact List.forall_mem_cons.mpr ⟨xv,rest⟩

theorem finish (h : ∀ i ∈ p, x i = a) (start : b ≠ a) :
    Can x b p a := by
  induction p generalizing b with
  | nil => exact start
  | cons v p ih =>
    obtain ⟨c,hc,ne⟩ := third a b
    exact ⟨c,by rw [h v List.mem_cons_self]; exact hc, ne,ih
      (fun i hi => h i (by simp [hi])) hc⟩

theorem odd (h : ∀ i ∈ p, x i = a) (start : b ≠ a) (len : p.length % 2 = 1) :
    Can x b p b := by
  induction p using List.twoStepInduction with
  | nil => simp at len
  | singleton v =>
    obtain ⟨c,hc,ne⟩ := third a b
    exact ⟨c,by rw [h v List.mem_cons_self]; exact hc,ne,ne.symm⟩
  | cons_cons v u p ih _ =>
    obtain ⟨c,hc,ne⟩ := third a b
    simp only [List.length_cons] at len
    exact ⟨c,by rw [h v List.mem_cons_self]; exact hc,ne,b,
      by rw [h u (by simp)]; exact start,ne.symm,ih (fun i hi => h i (by simp [hi])) (by omega)⟩

end Mettapedia.Combinatorics.WitnessRigidity.CycleLists
