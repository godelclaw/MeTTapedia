import Mettapedia.Combinatorics.WitnessRigidity.PureAdviceNormalize

/-!
# The normal form costs exactly the original number of slots
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PureAdvice
open Finset Module Submodule PrefixRank CutGap ScalarAdvice
open scoped Classical

variable {K D I J U : Type*} [Field K] [CommRing D] [Algebra K D]
noncomputable section

def pool (K : Type*) [Field K] [Algebra K D]
    {s : Set I} (v : s → D) (w : (sᶜ : Set I) → D) (i : I) : base K D :=
  if h : i ∈ s then mark K (v ⟨i,h⟩) else output K (w ⟨i,h⟩)

theorem generate {s : Set I} {v : s → D} {w : (sᶜ : Set I) → D} {f : U → D}
    (h : ∀ u, f u ∈ Space K v w) : Supplies K (pool K v w) (output K ∘ f) := by
  let V := Algebra.adjoin K (Set.range (pool K v w))
  have a (i : s) : mark K (v i) ∈ V :=
    Algebra.subset_adjoin ⟨i.val,by simp [pool,i.property]⟩
  have b (j : (sᶜ : Set I)) : output K (w j) ∈ V :=
    Algebra.subset_adjoin ⟨j.val,by simp [pool,show j.val ∉ s from j.property]⟩
  intro u
  apply output_span _ (h u)
  rintro (j|p)
  · exact b j
  · induction p using Sym2.inductionOn with
    | _ i j =>
      change output K (v i * v j) ∈ V
      rw [← marks]
      exact V.mul_mem (a i) (a j)

theorem characterization [Nontrivial D] (f : U → D) :
    (∃ g : I → base K D, Supplies K g (output K ∘ f)) ↔ Normal K I f := by
  constructor
  · rintro ⟨_,h⟩
    exact normalize h
  · rintro ⟨_,v,w,_,h⟩
    exact ⟨pool K v w,generate h⟩

theorem dimension [Fintype I] [Fintype J] {v : I → D} {w : J → D} {f : U → D}
    (h : ∀ u, f u ∈ Space K v w) :
    finrank K (span K (Set.range f)) ≤ Fintype.card J + (Fintype.card I + 1).choose 2 := by
  have le : span K (Set.range f) ≤ Space K v w := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact h u
  unfold Space at le
  have := Module.Finite.span_of_finite K (Set.finite_range (pieces v w))
  apply (Submodule.finrank_mono le).trans
  have t := finrank_range_le_card (R := K) (pieces v w)
  rw [Fintype.card_sum,Sym2.card] at t
  exact t

theorem choose_le (r m : ℕ) (h : r ≤ m) :
    (m-r) + (r+1).choose 2 ≤ (m+1).choose 2 := by
  induction h with
  | refl => simp
  | @step m h ih =>
    rw [Nat.choose_succ_succ (m+1) 1,Nat.choose_one_right,show Nat.succ 1 = 2 from rfl]
    omega

theorem bound [Fintype I] [Nontrivial D] {g : I → base K D} {f : U → D}
    (h : Supplies K g (output K ∘ f)) :
    finrank K (span K (Set.range f)) ≤ (Fintype.card I + 1).choose 2 := by
  obtain ⟨s,v,w,_,hw⟩ := normalize h
  apply (dimension hw).trans
  have eq : Fintype.card (sᶜ : Set I) = Fintype.card I - Fintype.card s :=
    Fintype.card_subtype_compl (fun i => i ∈ s)
  rw [eq]
  exact choose_le _ _ (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)

theorem lower [Fintype I] [Fintype U] [Nontrivial D] {g : I → base K D} {f : U → D}
    (h : Supplies K g (output K ∘ f)) (ind : LinearIndependent K f) :
    Fintype.card U ≤ (Fintype.card I + 1).choose 2 :=
  (finrank_span_eq_card ind) ▸ bound h

theorem words [Fintype I] {E : Type*} [Fintype E] {n : ℕ} {pos : Fin n ↪ ℕ}
    {g : I → base K (Symbols K E)} (h : Supplies K g (exampleTable K E pos)) :
    Fintype.card E ^ n ≤ (Fintype.card I + 1).choose 2 := by
  simpa only [Word,Fintype.card_fun,Fintype.card_fin] using lower h (independent pos)

end

end Mettapedia.Combinatorics.WitnessRigidity.PureAdvice
