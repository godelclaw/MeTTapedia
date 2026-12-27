import Mettapedia.Combinatorics.WitnessRigidity.SchurMDSExpand

/-!
# A small dependence extends to a hyperplane with an extra point
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem span_detect (h : Detect A s i) (st : s ⊆ t) (e : dim A s = dim A t) :
    Detect A t i := by
  obtain ⟨x,hx,nx⟩ := h
  obtain ⟨a,z⟩ := mem_cut.mp hx
  exact ⟨x,mem_cut.mpr ⟨a,zero_of_dim st e a z⟩,nx⟩

theorem overfull {n : ℕ} (rk : dim A t = n+1)
    (st : s ⊆ t) (size : s.card ≤ n) (out : i ∉ s) (no : ¬Detect A s i) :
    ∃ u ⊆ t, Free A u ∧ u.card = n ∧ i ∉ u ∧ ¬Detect A u i := by
  obtain ⟨v,vs,hv,card⟩ := get_free A (le_refl (dim A s))
  obtain ⟨w,vw,wt,hw,eq⟩ := extend_free hv (vs.trans st)
    ((card_le_card vs).trans size) (by omega)
  have no' : ¬Detect A v i := fun d => no (span_detect d vs ((show dim A v = v.card from hv).trans card))
  refine ⟨w,wt,hw,eq,?_,fun d => no' (d.shrink vw)⟩
  intro iw
  apply no'
  exact (hw.pick iw).shrink (fun k hk =>
    mem_erase.mpr ⟨fun e => out (e ▸ vs hk),vw hk⟩)

/-- The minimum weight is measured on t, ignoring words that vanish throughout t. -/
def Distance (A : Code I) (t : Finset I) (d : ℕ) :=
  ∀ x ∈ A, (∃ i ∈ t, x i ≠ 0) → d ≤ (t.filter fun i => x i ≠ 0).card

theorem forced_general {n : ℕ} (rk : dim A t = n+1) (a : Full A) (b : Full B)
    (p : General B t 2) (wt : Distance A t 3) (upper : dim (A*B) t ≤ n+3) :
    General A t n := by
  apply general_of_pick
  intro s st size i hi out
  by_contra no
  obtain ⟨u,ut,free,card,fresh,nd⟩ := overfull rk st size out no
  have large := free.expand a b (i := i) fun j hj =>
    p.pick (singleton_subset_iff.mpr (ut hj)) (by simp) hi
      (by simpa using (show i ≠ j from fun e => fresh (e.symm ▸ hj)))
  have eq : dim A (insert i u) = n := by rw [dim_eq_of_depend nd,free,card]
  obtain ⟨k,hk,x,hx,nz⟩ := extend_one (show dim A (insert i u) < dim A t by omega)
  have cmp := outside hx B t
  rw [union_eq_right.mpr (insert_subset hi ut),large,card_insert_of_notMem fresh,card] at cmp
  have low := p.lower (wt x (cut_le A _ hx) ⟨k,hk,nz⟩) (filter_subset _ _)
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
