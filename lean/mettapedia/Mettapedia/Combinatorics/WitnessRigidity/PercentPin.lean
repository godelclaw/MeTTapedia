import Mettapedia.Combinatorics.WitnessRigidity.GapMass

/-!
# Completing an observed zero on each of several isolated edges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PercentRead
open Finset CrossRead CrossMass RereadGap
open scoped Classical

noncomputable section

variable {I A B J : Type*}
variable {L : Reader I A} {R : Reader I B} {E : A → B → Prop} {edge : I → I → Prop}
variable {p : Bits I → A} {s : Bits I → B} {w m : Bits I → ℝ}
variable {x y z : Bits I} {a : A} {b : B}
variable {u v : J → I} {r : ℕ} {t : ℝ}

variable {i j : I} {S : Finset I} [Fintype I]

/-- An observation which already sees a zero on the edge can be
extended to two zeros at a multiplicative cost of at most 1/(1-t). -/
def ExtendsZero (m : Bits I → ℝ) (i j : I) (t : ℝ) :=
  ∀ x S, x i = false → x j = false → i ∈ S ∨ j ∈ S →
    (1-t) * cyl m x S ≤ cyl m x (S ∪ {i,j})

theorem zero_symm (h : ExtendsZero m i j t) : ExtendsZero m j i t := by
  intro x S hj hi hs
  rw [pair_comm]
  exact h x S hi hj hs.symm

theorem zero_extension (hm : Distribution m) (he : Isolated m i j t)
    (ht : 0 ≤ t) (hl : t ≤ 1) : ExtendsZero m i j t := by
  intro x S hi hj hs
  have hh : (1-t) * localMass t x i j S ≤ localMass t x i j (S ∪ {i,j}) := by
    have hu : 0 < 1+t := by positivity
    by_cases h : i ∈ S <;> by_cases k : j ∈ S
    · simp [localMass,h,k,hi,hj]
      exact mul_le_of_le_one_left (div_nonneg (by linarith) hu.le) (by linarith)
    · simp [localMass,h,k,hi,hj,marginal,div_eq_mul_inv]
    · simp [localMass,h,k,hi,hj,marginal,div_eq_mul_inv]
    · exact (hs.elim h k).elim
  have hg : (S ∪ {i,j}) \ {i,j} = S \ {i,j} := by ext; simp; tauto
  rw [he.project,he.project x (S ∪ {i,j}),hg,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (cyl_pos hm x _)

def endsOf (u v : J → I) (T : Finset J) := T.biUnion fun a => {u a, v a}

omit [Fintype I] in
theorem ends_mem {T : Finset J} {a : J} (ha : a ∈ T) :
    u a ∈ endsOf u v T ∧ v a ∈ endsOf u v T :=
  ⟨mem_biUnion.mpr ⟨a,ha,by simp⟩,mem_biUnion.mpr ⟨a,ha,by simp⟩⟩

theorem many_zeros (he : ∀ a, ExtendsZero m (u a) (v a) t) (hl : t ≤ 1)
    (T : Finset J) (hp : ∀ a ∈ T, u a ∈ S ∨ v a ∈ S)
    (hx : ∀ i ∈ endsOf u v T, x i = false) :
    (1-t)^T.card * cyl m x S ≤ cyl m x (S ∪ endsOf u v T) := by
  induction T using Finset.induction_on with
  | empty => simp [endsOf]
  | @insert a T ha ih =>
    have hm : endsOf u v (insert a T) = endsOf u v T ∪ {u a,v a} := by
      simp [endsOf,biUnion_insert,union_comm]
    have h₁ := hp a (mem_insert_self _ _)
    rw [hm] at hx ⊢
    rw [card_insert_of_notMem ha,pow_succ',mul_assoc,← union_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left
      (ih (fun b hb => hp b (mem_insert_of_mem hb)) (fun i hi => hx i (mem_union_left _ hi)))
      (sub_nonneg.mpr hl)) ?_
    exact he a _ _ (hx _ (by simp)) (hx _ (by simp))
      (h₁.imp (mem_union_left _) (mem_union_left _))

end

end Mettapedia.Combinatorics.WitnessRigidity.PercentRead
