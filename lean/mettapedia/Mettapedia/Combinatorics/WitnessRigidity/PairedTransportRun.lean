import Mettapedia.Combinatorics.WitnessRigidity.ForestTransportObstruction
import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportApproximation

/-!
# Choosing many starting points with one possible exit under a permutation
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport
open scoped Classical


variable {X : Type*}

def ClosedExcept (τ : Equiv.Perm X) (s : Finset X) (x : X) :=
  ∀ y ∈ s, τ y ∈ s ∨ τ y = x

theorem grow (τ : Equiv.Perm X) (a : Finset X) (n : ℕ) (hn : n ≤ a.card)
    (x₀ : X) :
    ∃ (s : Finset X) (x : X), s.card = n ∧ ClosedExcept τ s x ∧
      ∀ y ∈ s, ∃ z ∈ a, ∃ j < n, y = (τ^[j]) z := by
  induction n with
  | zero => exact ⟨∅,x₀,by simp [ClosedExcept]⟩
  | succ n ih =>
    obtain ⟨s,x,hs,hc,hr⟩ := ih (by omega)
    have he : ∃ v, v ∉ s ∧ (∀ y ∈ s, τ y ∈ insert v s) ∧
        ∃ z ∈ a, ∃ j < n + 1, v = (τ^[j]) z := by
      by_cases h : ∀ y ∈ s, τ y ∈ s
      · obtain ⟨v,hv,hv'⟩ := exists_mem_notMem_of_card_lt_card (show s.card < a.card by omega)
        exact ⟨v,hv',fun y hy => mem_insert_of_mem (h y hy),v,hv,0,by omega,rfl⟩
      push Not at h
      obtain ⟨y,hy,hh⟩ := h
      obtain ⟨z,hz,j,hj,hj'⟩ := hr y hy
      have hv := (hc y hy).resolve_left hh
      refine ⟨τ y,hh,fun w hw => mem_insert.mpr ((hc w hw).symm.imp_left
        (fun h => h.trans hv.symm)),z,hz,j+1,by omega,?_⟩
      rw [hj',Function.iterate_succ_apply']
    obtain ⟨v,hv,h,hz⟩ := he
    refine ⟨insert v s,τ v,by rw [card_insert_of_notMem hv,hs],?_,?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact Or.inr rfl
      exact Or.inl (h w hw)
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact hz
    obtain ⟨z,hz,j,hj,hj'⟩ := hr w hw
    exact ⟨z,hz,j,by omega,hj'⟩

variable [Fintype X]

theorem run (τ : Equiv.Perm X) (b : Finset X) (n : ℕ) (hn : 0 < n)
    (ha : n * b.card + n ≤ Fintype.card X) :
    ∃ (s : Finset X) (x : X), s.card = n ∧ ClosedExcept τ s x ∧ Disjoint s b := by
  let d (j : Fin n) := Equiv.ofBijective (τ^[j.val]) (τ.bijective.iterate _)
  let f (z : Fin n × X) := (d z.1).symm z.2
  let u := ((univ : Finset (Fin n)) ×ˢ b).image f
  have hh : u.card ≤ n * b.card := card_image_le.trans (by simp)
  have he : n ≤ (univ \ u).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X)
  obtain ⟨s,x,hs,hc,hr⟩ := grow τ _ n he x₀
  refine ⟨s,x,hs,hc,disjoint_left.mpr ?_⟩
  intro y hy hb
  obtain ⟨z,hz,j,hj,rfl⟩ := hr y hy
  exact (mem_sdiff.mp hz).2 (mem_image.mpr ⟨(⟨j,hj⟩,_),mem_product.mpr ⟨mem_univ _,hb⟩,
    (d ⟨j,hj⟩).symm_apply_apply z⟩)

end Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
