import Mettapedia.Combinatorics.WitnessRigidity.OrderFiltration
import Mettapedia.Combinatorics.WitnessRigidity.SplitCosts

/-!
# Filtered spaces of weighted affine readings

Subspaces consist of tables, so readings agreeing on the support
are automatically identified. The three levels measure orders
m, m+1 and m+2 on top of the automatic m−1.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x : Finset ι} {i : ι} {b : Bool} {m r : ℕ}
  {U V : Submodule F (Finset ι → F)} {S : Finset (Finset ι)}

def Family (f : Finset ι → F) (Y : Finset ι)
    (V : Submodule F (Finset ι → F)) := ∀ u ∈ V, ∃ g, Centered f Y g ∧ f*g = u

theorem Family.branch (hs : Family f (insert i Y) V) (hi : i ∉ Y) (b : Bool) :
    Family (cut F i b f) Y (V.map (cut F i b)) := by
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨g,d,rfl⟩ := hs u hu
  exact ⟨g,branch_centered d hi _,(cut_mul ..).symm⟩

theorem Family.carries (hs : Family f Y V) :
    Carries (univ.filter fun x => f x ≠ 0) V := by
  intro u hu
  obtain ⟨g,d,rfl⟩ := hs u hu
  exact fun x hx => mem_filter.mpr ⟨mem_univ _,left_ne_zero_of_mul hx⟩

theorem Family.order (hs : Family f Y V) (p : Pivot f Y) :
    V ≤ vanishing ι F (Y.card-1) := by
  intro u hu
  obtain ⟨g,d,rfl⟩ := hs u hu
  exact p.lower.mul_linear d.linear

theorem Family.rank (hs : Family f Y V) (p : Pivot f Y) :
    finrank F V < weight f := by
  let A := V ⊔ Submodule.span F {f}
  have sub : V < A := by
    refine lt_of_le_not_ge le_sup_left (fun le => p.detects ?_)
    have mem : f ∈ A := Submodule.mem_sup_right (Submodule.subset_span (by simp))
    obtain ⟨g,d,e⟩ := hs f (le mem)
    exact e ▸ (show face (f*g) Y ∅ = 0 from d.zero _ (empty_subset _))
  have cov : Carries (univ.filter fun x => f x ≠ 0) A := by
    intro u hu x hx
    obtain ⟨v,hv,w,hw,e⟩ := Submodule.mem_sup.mp hu
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    by_cases h : v x = 0
    · refine mem_filter.mpr ⟨mem_univ _,fun z => hx ?_⟩
      rw [← e]
      simp [h,z]
    exact hs.carries v hv x h
  exact (Submodule.finrank_lt_finrank_of_lt sub).trans_le cov.rank

theorem Family.exists_direction (hs : Family f Y V) (h : 0 < finrank F (level V m)) :
    ∃ g, Direction f Y g m ∧ f*g ∈ V := by
  obtain ⟨u,hu,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.finrank_eq_zero.mpr h.ne')
  obtain ⟨g,d,rfl⟩ := hs u hu.1
  exact ⟨g,⟨d,live_iff.mpr nz,hu.2⟩,hu.1⟩

/-- A single evaluation either costs one dimension or gives no information. -/
def annihilate (V : Submodule F (Finset ι → F)) (x : Finset ι) :=
  V ⊓ LinearMap.ker (LinearMap.proj x : (Finset ι → F) →ₗ[F] F)

omit [DecidableEq ι] in
theorem eval_rank (V : Submodule F (Finset ι → F)) (x : Finset ι) :
    finrank F V ≤ finrank F (annihilate V x) + 1 := by
  let k : (Finset ι → F) →ₗ[F] F := LinearMap.proj x
  have t := (V.map k).finrank_le
  rw [finrank_self] at t
  unfold annihilate
  rw [← rank_nullity V k,add_comm]
  exact Nat.add_le_add_left t _

theorem Family.companion (hs : Family f Y V) (a : Live f g)
    (h : 2 ≤ finrank F (level V m)) : ∃ w, Direction f Y w m ∧ Independent f g w := by
  obtain ⟨x,nz,hx⟩ := a
  have := eval_rank (level V m) x
  have pos : 0 < finrank F (annihilate (level V m) x) := by omega
  obtain ⟨u,hu,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.finrank_eq_zero.mpr pos.ne')
  obtain ⟨w,d,rfl⟩ := hs u hu.1.1
  refine ⟨w,⟨d,live_iff.mpr ne,hu.1.2⟩,?_⟩
  intro c
  by_contra! e
  have z : f x * w x = 0 := LinearMap.mem_ker.mp hu.2
  have eq := (mul_eq_zero.mp z).resolve_left nz
  have t := (mul_eq_zero.mp ((e x nz).symm.trans eq)).resolve_left hx
  apply ne
  ext y
  by_cases y0 : f y = 0
  · simp [y0]
  simp [e y y0,t]

omit [Fintype ι] in
theorem complement (u : Finset ι → F) (i : ι) (b : Bool) :
    u - cut F i b u = cut F i (!b) u := by
  ext x
  by_cases h : onSide i b x <;> simp [cut_apply,other,h]

theorem Family.link (hs : Family f Y V) (bad : ¬ Preserved V i m) :
    finrank F (level V m) < finrank F V ∧
      ∃ g, Direction f Y g m ∧ Linked f g i m ∧ f*g ∈ V := by
  unfold Preserved at bad
  push Not at bad
  obtain ⟨b,u,hu,k,ne⟩ := bad
  refine ⟨Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (level_le ..) (fun le => ne (le k))),?_⟩
  have nz : u ≠ 0 := by
    intro e
    exact ne (by rw [e,map_zero]; exact Submodule.zero_mem _)
  have both (c) : cut F i c u ∈ V ∧ cut F i c u ∉ level V m := by
    rcases (show c = b ∨ c = (!b) by cases c <;> cases b <;> decide) with rfl|rfl
    · exact ⟨k,ne⟩
    rw [← complement]
    exact ⟨V.sub_mem hu.1 k,fun h => ne (by simpa using (level V m).sub_mem hu h)⟩
  obtain ⟨g,d,rfl⟩ := hs u hu.1
  refine ⟨g,⟨d,live_iff.mpr nz,hu.2⟩,⟨?_,?_⟩,hu.1⟩
  · intro c
    obtain ⟨l,r,e⟩ := hs _ (both c).1
    exact ⟨l,r.linear,e⟩
  exact fun c t => (both c).2 ⟨(both c).1,t⟩

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
