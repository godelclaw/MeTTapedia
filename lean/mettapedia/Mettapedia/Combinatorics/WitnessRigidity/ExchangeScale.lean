import Mettapedia.Combinatorics.WitnessRigidity.StabilityScale
import Mettapedia.Combinatorics.WitnessRigidity.ProbeCount

/-!
# Two punctured faces attain the full dimension scale

Exchange r sites of a monomial. The difference of the two monomials
has the two faces as its support with their intersection deleted.
For r at least two every unpinned site still carries a cube edge.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}
variable {r : ℕ}

open Filtration Module

theorem exchange_weight (h : T ∈ grid D r r) :
    2^r * weight (swapped D T) + 2 * 2^Dᶜ.card = 2^r * (2 * 2^Dᶜ.card) := by
  have v := volume D T
  rw [(grid_mem.mp h).2] at v
  have t := swap_weight h
  rw [← v]
  linarith [congrArg (2^r * ·) t]

theorem exchange_lead (h : T ∈ grid D r r) (pos : 0 < r) :
    DegreeLE (swapped D T) D.card ∧ coefficient (swapped D T) D = 1 ∧
      Pivot (twist (swapped D T)) Dᶜ := by
  have eq : T.card = D.card := by
    have := sizes D T
    have := grid_mem.mp h
    omega
  have degree : DegreeLE (swapped D T) D.card :=
    ((monomial_cost F D).sub ((monomial_cost F T).mono eq.le)).degree
  have ne : T ≠ D := fun e => missing (grid_mem.mp h).2 pos e.subset
  have lead : coefficient (swapped D T) D = 1 := by simp [invisible D ne,coefficient_monomial]
  have k : DegreeLE (swapped D T) Dᶜᶜ.card := by simpa
  have c : coefficient (swapped D T) Dᶜᶜ ≠ 0 := by simp [lead]
  rw [coefficient_eq] at c
  exact ⟨degree,lead,k.on_complement,right_ne_zero_of_mul c⟩

omit [Fintype ι] in
theorem edge_room (large : 2 ≤ (T \ D).card) (i : ι) :
    ¬ T ⊆ insert i D := by
  intro u
  have z : T \ D ⊆ {i} := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact mem_singleton.mpr ((mem_insert.mp (u a)).resolve_right b)
  have := card_le_card z
  rw [card_singleton] at this
  omega

theorem exchange_edges (h : T ∈ grid D r r) (big : 2 ≤ r)
    (hi : i ∈ (D ∩ T)ᶜ) : ∃ x, i ∉ x ∧ swapped D T x ≠ 0 ∧ swapped D T (insert i x) ≠ 0 := by
  obtain ⟨d,t⟩ := grid_mem.mp h
  by_cases u : i ∈ D
  · have v : i ∉ T := fun a => mem_compl.mp hi (mem_inter.mpr ⟨u,a⟩)
    exact ⟨T,v,by simp [swapped,monomial,missing d (by omega)],
      by simp [swapped,monomial,edge_room (D := T) (T := D) (by omega) i]⟩
  exact ⟨D,u,by simp [swapped,monomial,missing t (by omega)],
    by simp [swapped,monomial,edge_room (D := D) (T := T) (by omega) i]⟩

theorem edges_rank (live : ∃ x, f x ≠ 0)
    (edge : ∀ i ∈ S, ∃ x, i ∉ x ∧ f x ≠ 0 ∧ f (insert i x) ≠ 0) :
    1 + S.card ≤ finrank F (readings f) := by
  rw [← Fintype.card_coe S]
  refine readings_lower (z := fun j : S => bit F j.val) (fun _ => LinearForm.bit ..) ?_
  intro a e
  have z : a.2 = 0 := by
    funext j
    obtain ⟨x,miss,m,n⟩ := edge _ j.property
    have w := sub_eq_zero.mpr ((e _ n).trans (e _ m).symm)
    rw [add_sub_add_left_eq_sub,← sum_sub_distrib,
      sum_eq_single_of_mem j (mem_univ _)] at w
    · simpa [bit,miss] using w
    intro k _ ne
    have : k.val ≠ j.val := fun d => ne (Subtype.ext d)
    simp [bit,this]
  obtain ⟨x,hx⟩ := live
  exact Prod.ext (by simpa [z] using e x hx) z

theorem exchange_rank (h : T ∈ grid D r r) (big : 2 ≤ r) :
    finrank F (residualSpace (twist (swapped D T)) Dᶜ) = r := by
  have p := (exchange_lead h (by omega)).2.2
  have b : Below (weight (twist (swapped D T))) Dᶜ.card r := by
    have := exchange_weight h
    have := base_weight D
    rw [Below,weight_twist]
    omega
  apply le_antisymm (p.stability_rank b)
  have w := edges_rank (f := twist (swapped D T)) (S := (D ∩ T)ᶜ)
    (weight_pos.mp (lt_of_lt_of_le (by positivity) p.minimum)) (by
      intro i hi
      obtain ⟨x,nz,m,n⟩ := exchange_edges h big hi
      exact ⟨x,nz,(twist_ne ..).mpr m,(twist_ne ..).mpr n⟩)
  rw [dimension p,card_compl,card_compl] at w
  have := card_sdiff_add_card_inter D T
  have := (grid_mem.mp h).1
  have := card_le_univ D
  omega

/-- All shapes with room for r exchanges attain the bound. -/
theorem sharp_scale (D : Finset ι) (big : 2 ≤ r) (d : r ≤ D.card) (m : r ≤ Dᶜ.card) :
    ∃ f : Finset ι → F, DegreeLE f D.card ∧ coefficient f D = 1 ∧ Pivot (twist f) Dᶜ ∧
      2^r * weight f + 2 * 2^Dᶜ.card = 2^r * (2 * 2^Dᶜ.card) ∧
      finrank F (residualSpace (twist f) Dᶜ) = r := by
  have pos : 0 < (grid D r r).card := by
    rw [grid_card]
    exact Nat.mul_pos (Nat.choose_pos d) (Nat.choose_pos m)
  obtain ⟨T,ht⟩ := card_pos.mp pos
  obtain ⟨u,v,p⟩ := exchange_lead ht (by omega)
  exact ⟨swapped D T,u,v,p,exchange_weight ht,exchange_rank ht big⟩

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
