import Mettapedia.Combinatorics.WitnessRigidity.PrivateCutBound

/-!
# How many assumptions can support a line containing two private sets?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateCut
open Finset Mettapedia.Combinatorics.WitnessRigidity.Comparison Mettapedia.Combinatorics.WitnessRigidity.ProofPullback
open scoped Classical

variable {X Y : Type*} {m n : ℕ} {F : Source X Y m} {D : ℕ → Test X Y}

noncomputable section

/-- No single-comparison rejection region inside the union of
w or fewer source violations contains two whole private sets. -/
def resist (F : Source X Y m) (w : ℕ) :=
  ∀ (s : Finset ℕ), #s ≤ w → ∀ G : Test X Y, single G →
    (∀ x y, ¬G x y → ∃ i : Fin m, i.val ∈ s ∧ ¬F i x y) →
    ∀ i j, (∀ x y, exclusive F i x y → ¬G x y) →
      (∀ x y, exclusive F j x y → ¬G x y) → i = j

theorem support (h : RCC F n D) {j : ℕ} (hj : j < n) :
    ∃ s : Finset ℕ, #s ≤ 1 + (j+1-m) ∧
      ∀ x y, ¬D j x y → ∃ i : Fin m, i.val ∈ s ∧ ¬F i x y := by
  by_cases a : j < m
  · have eq := h.first ⟨j,a⟩
    change D j = _ at eq
    exact ⟨{j},by simp,fun _ _ g => ⟨⟨j,a⟩,mem_singleton_self _,eq ▸ g⟩⟩
  have top : hits (bad D) {j} (bad D j) := fun _ g => ⟨j,mem_singleton_self _,g⟩
  obtain ⟨s,e,g,b⟩ := frontier (h.prices le_rfl) (k := j+1) (by omega) hj
    (by intro i hi; rw [mem_singleton.mp hi]; omega) top
  simp only [id,card_singleton] at b
  refine ⟨s,by omega,?_⟩
  intro x y t
  obtain ⟨k,hk,p⟩ := g (x,y) t
  refine ⟨⟨k,e k hk⟩,hk,?_⟩
  rw [← h.first]
  exact p

theorem resist.bound {w : ℕ} (a : resist F w) (e : essential F)
    (lo : 1 ≤ w) (hi : w ≤ m) (h : RCC F n D) :
    2*(2*m-1) + (w-1) ≤ 2*n := by
  have base := baseline e h
  have small : narrow F D (m+w-1) := by
    intro j hj i k
    have jn : j < n := by omega
    obtain ⟨s,b,g⟩ := support h jn
    exact a s (by omega) _ (h.lines _ jn) g i k
  have := delay h e small (by omega) (by omega)
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateCut
