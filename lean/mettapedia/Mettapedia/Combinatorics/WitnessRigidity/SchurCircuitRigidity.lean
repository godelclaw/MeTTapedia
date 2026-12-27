import Mettapedia.Combinatorics.WitnessRigidity.SchurCircuitDelete

/-!
# A second relation would permit deletion of a column
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

structure Circuit (o : I) (w : I → ℚ) (A : Code I) : Prop where
  rel : Relation w A
  nz : ∀ i, w i ≠ 0
  rigid : ∀ v, Relation v A → v o = 0 → v = 0

omit [Fintype I] in
theorem tally_sub (w v x : I → ℚ) (s : Finset I) :
    tally (w-v) s x = tally w s x - tally v s x := by
  simp only [tally_sum,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem Relation.combo (a : Relation w A) (b : Relation v A) (r : ℚ) :
    Relation (w - r • v) A := by
  intro x hx
  rw [tally_sub,tally_scalar,a x hx,b x hx,mul_zero,sub_zero]

theorem Shortest.circuit (p : Shortest o w A B C D E) :
    Circuit o w (A*(B*(C*(D*E)))) := by
  refine ⟨p.rel,p.ne,?_⟩
  intro v hv zero
  funext i
  by_contra n
  have ne : v i ≠ 0 := n
  have q : Five o (w - (w i/v i) • v) A B C D E :=
    ⟨p.a,p.b,p.c,p.d,p.e,by simpa [zero] using p.target,p.rel.combo hv _⟩
  exact p.dense q i (by rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ ne,sub_self])

theorem Circuit.unique (p : Circuit o w A) (h : Relation v A) :
    v = (v o / w o) • w :=
  sub_eq_zero.mp (p.rigid _ (h.combo p.rel _) (by
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ (p.nz o),sub_self]))

theorem Circuit.connected (p : Circuit o w A) : Connected A := by
  intro f hf i j
  have h : Relation (w*f) A := by
    intro x hx
    rw [← tally_mul]
    exact p.rel _ (hf x hx)
  have e (k) : f k = (w*f) o / w o := by
    have eq := congrFun (p.unique h) k
    rw [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_comm (w k)] at eq
    exact mul_right_cancel₀ (p.nz k) eq
  exact (e i).trans (e j).symm

theorem Circuit.no_part (p : Circuit o w A) (st : s ⊆ Ordinary o) (yes : s.Nonempty) :
    ¬∀ x ∈ A, tally w s x = 0 := by
  intro h
  have rel : Relation (w*mask s) A := by
    intro x hx
    rw [← tally_mul,tally_mask _ _ (subset_univ _)]
    exact h x hx
  have no : o ∉ s := fun m => ordinary_iff.mp (st m) rfl
  have z := p.rigid _ rel (by rw [Pi.mul_apply,mask_off no,mul_zero])
  obtain ⟨i,m⟩ := yes
  exact p.nz i (by simpa only [Pi.mul_apply,mask_on m,mul_one,Pi.zero_apply] using congrFun z i)

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
