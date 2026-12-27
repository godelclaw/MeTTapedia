import Mettapedia.Combinatorics.WitnessRigidity.ProofPullbackFrontier

/-!
# The number of necessary assumptions bounds length even with shared lines
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open Finset Mettapedia.Combinatorics.WitnessRigidity.Comparison
open scoped Classical

variable {X Y I : Type*}

noncomputable section

variable {m n : ℕ} {F : Source X Y m} {D : ℕ → Test X Y}

def bad (D : ℕ → Test X Y) (i : ℕ) (u : X × Y) := ¬D i u.1 u.2

theorem RCC.prices (h : RCC F n D) {r : ℕ} (a : m ≤ r) :
    priced r n (bad D) id := by
  intro i lo hi
  obtain ⟨j,k,l,b,t⟩ := h.steps i (a.trans lo) hi
  refine ⟨Nat.le_succ _,{j,k},?_,?_,?_⟩
  · intro u e
    rcases (show u = j ∨ u = k by simpa using e) with rfl|rfl <;> assumption
  · have c : #({j,k} : Finset ℕ) ≤ 2 := card_le_two
    simp only [id]
    omega
  rintro ⟨x,y⟩ v
  by_cases f : D j x y
  · exact ⟨k,by simp,fun g => v (t x y f g)⟩
  exact ⟨j,by simp,f⟩

theorem RCC.cut (h : RCC F n D) {r : ℕ} (a : m ≤ r) (b : r ≤ n) :
    ∃ t : Finset ℕ, (∀ j ∈ t, j < r) ∧
      (∀ x y, ∃ j ∈ t, ¬D j x y) ∧ #t + r ≤ 1 + n := by
  have pos := h.positive
  have top : hits (bad D) {n-1} (fun _ => True) :=
    fun u _ => ⟨_,mem_singleton_self _,h.last u.1 u.2⟩
  obtain ⟨t,l,p,q⟩ := frontier (h.prices a) b le_rfl
    (by intro j e; rw [mem_singleton.mp e]; omega) top
  exact ⟨t,l,fun x y => p (x,y) trivial,by simpa using q⟩

def exclusive (F : Source X Y m) (i : Fin m) (x : X) (y : Y) :=
  ¬F i x y ∧ ∀ j, ¬F j x y → j = i

def essential (F : Source X Y m) :=
  ∀ i, ∃ x y, exclusive F i x y

theorem baseline (e : essential F) (h : RCC F n D) : 2*m ≤ n+1 := by
  obtain ⟨t,l,c,b⟩ := h.cut le_rfl h.contains
  have sub : range m ⊆ t := by
    intro i hi
    obtain ⟨x,y,_,u⟩ := e ⟨i,mem_range.mp hi⟩
    obtain ⟨j,hj,v⟩ := c x y
    have q := h.first ⟨j,l j hj⟩
    change D j = _ at q
    rw [q] at v
    have f : j = i := congrArg Fin.val (u _ v)
    exact f ▸ hj
  have := card_le_card sub
  rw [card_range] at this
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
