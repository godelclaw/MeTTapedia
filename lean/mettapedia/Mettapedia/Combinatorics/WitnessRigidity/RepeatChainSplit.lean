import Mettapedia.Combinatorics.WitnessRigidity.RepeatChainGap

/-!
# Extending a demand for two colours to a split with two letters on each side
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
open Finset
open scoped Classical

variable {A : Type*}

noncomputable section

variable [Fintype A]

theorem wide_size [Nonempty A] {o : A → Bool} (h : wide o) : 4 ≤ Fintype.card A := by
  let T := univ.filter fun i => o i = true
  obtain ⟨i⟩ := ‹Nonempty A›
  obtain ⟨x,hx,_⟩ := h true i
  obtain ⟨y,hy,ny⟩ := h true x
  obtain ⟨z,hz,_⟩ := h false i
  obtain ⟨w,hw,nw⟩ := h false z
  have a : 1 < #T := one_lt_card.mpr ⟨y,by simp [T,hy],x,by simp [T,hx],ny⟩
  have b : 1 < #Tᶜ := one_lt_card.mpr ⟨w,by simp [T,hw],z,by simp [T,hz],nw⟩
  rw [card_compl] at b
  omega

omit [Fintype A] in
theorem wide_of_pair {T : Finset A} {o : A → Bool} {b : Bool} (size : 1 < #T)
    (label : ∀ i ∈ T, o i = b) (i : A) : ∃ j, o j = b ∧ j ≠ i := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp size
  by_cases e : x = i
  · exact ⟨y,label y hy,e ▸ ne.symm⟩
  exact ⟨x,label x hx,e⟩

theorem extend (k : 4 ≤ Fintype.card A) {x y u v : A}
    (a : x ≠ y) (b : u ≠ v) (c : x ≠ u) (d : y ≠ v) :
    ∃ o : A → Bool, wide o ∧ o x = true ∧ o y = false ∧ o u = false ∧ o v = true := by
  let L : Finset A := {x,v}
  let R : Finset A := {y,u}
  have dis : L ⊆ Rᶜ := by
    intro i hi
    rcases (show i = x ∨ i = v by simpa [L] using hi) with rfl|rfl <;>
      simp [R,a,b.symm,c,d.symm]
  have r : #R ≤ 2 := card_le_two
  obtain ⟨T,lt,tr,size⟩ := exists_subsuperset_card_eq dis card_le_two
    (by rw [card_compl]; omega : 2 ≤ #Rᶜ)
  let o := fun i => decide (i ∈ T)
  have f (i) (hi : i ∈ R) : o i = false := by
    exact decide_eq_false (fun h => mem_compl.mp (tr h) hi)
  refine ⟨o,?_,decide_eq_true (lt (by simp [L])),f _ (by simp [R]),f _ (by simp [R]),
    decide_eq_true (lt (by simp [L]))⟩
  intro t
  cases t
  · exact wide_of_pair (T := Tᶜ) (by rw [card_compl]; omega)
      (fun _ h => decide_eq_false (mem_compl.mp h))
  · exact wide_of_pair (T := T) (by omega) (fun _ h => decide_eq_true h)

end

end Mettapedia.Combinatorics.WitnessRigidity.RepeatChain
