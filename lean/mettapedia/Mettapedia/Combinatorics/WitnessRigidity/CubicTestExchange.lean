import Mettapedia.Combinatorics.WitnessRigidity.CubicTestThin

/-!
# Exchanging an endpoint forces another member of the last plane
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubicTest
open Finset
open scoped Classical

variable {I : Type*} {a b c d : Probe I} {s t u : Finset I}
variable {w f g : I → ℚ} {L : List (Probe I)} {i j k : I}

def Thin (a : Probe I) (s : Finset I) := ∀ t ⊆ s, Flat a t → t.card ≤ 3

theorem Thin.sub (p : Thin a s) (sub : t ⊆ s) : Thin a t :=
  fun _ h => p _ (h.trans sub)

def Cross (a : Probe I) (t : Finset I) :=
  ∃ i j, a.tag i ≠ a.tag j ∧ t = {i,j}

theorem Cross.size (h : Cross a t) : t.card = 2 := by
  obtain ⟨i,j,ne,rfl⟩ := h
  exact card_eq_two.mpr ⟨i,j,fun e => ne (congrArg _ e),rfl⟩

theorem Cross.kill (h : Cross a t) : Kill a t := by
  obtain ⟨i,j,ne,rfl⟩ := h
  exact Kill.cross ne

theorem Thin.pick (p : Thin a s) (many : 4 ≤ s.card) : ∃ t ⊆ s, Cross a t := by
  by_contra! h
  have flat : Flat a s := by
    intro i hi j hj
    by_contra ne
    exact h _ (insert_subset hi (singleton_subset_iff.mpr hj)) ⟨i,j,ne,rfl⟩
  have cap := p s Subset.rfl flat
  omega

theorem last_plane (p : Costs s [a,b]) (four : s.card = 4) (sub : t ⊆ s) (h : Cross a t) :
    Flat b (s \ t) :=
  ((p.drop h.kill).rigid (n := 1) (fun _ q => one_le_card.mpr q.nonempty)
    (by rw [card_sdiff_of_subset sub,h.size,four])).1

theorem exchange (p : Costs s [a,b]) (four : s.card = 4) (sub : t ⊆ s) (h : Cross a t) :
    ∃ i ∈ t, Flat b (insert i (s \ t)) := by
  have two : (s \ t).card = 2 := by rw [card_sdiff_of_subset sub,h.size,four]
  obtain ⟨k,l,kl,eq⟩ := card_eq_two.mp two
  have mk : k ∈ s \ t := by simp [eq]
  have ml : l ∈ s \ t := by simp [eq]
  have replace (i) (mi : i ∈ t) (j) (mj : j ∈ t) (ij : i ≠ j) (ne : a.tag i ≠ a.tag k) :
      Flat b (insert j (s \ t)) := by
    have swapped := last_plane p four
      (insert_subset (sub mi) (singleton_subset_iff.mpr (mem_sdiff.mp mk).1))
      (show Cross a {i,k} from ⟨i,k,ne,rfl⟩)
    have ll : l ∈ s \ ({i,k} : Finset I) := by
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp ml).1,by
        simp [show l ≠ i from fun e => (mem_sdiff.mp ml).2 (e.symm ▸ mi),kl.symm]⟩
    have jj : j ∈ s \ ({i,k} : Finset I) := by
      exact mem_sdiff.mpr ⟨sub mj,by
        simp [ij.symm,show j ≠ k from fun e => (mem_sdiff.mp mk).2 (e ▸ mj)]⟩
    exact (swapped.join (last_plane p four sub h) ll ml).inc
      (insert_subset (mem_union_left _ jj) subset_union_right)
  obtain ⟨i,j,ne,eqt⟩ := h
  have mi : i ∈ t := by simp [eqt]
  have mj : j ∈ t := by simp [eqt]
  have ij : i ≠ j := fun e => ne (congrArg _ e)
  by_cases ik : a.tag i = a.tag k
  · exact ⟨i,mi,replace j mj i mi ij.symm (fun jk => ne (ik.trans jk.symm))⟩
  exact ⟨j,mj,replace i mi j mj ij ik⟩

end Mettapedia.Combinatorics.WitnessRigidity.CubicTest
