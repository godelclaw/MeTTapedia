import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoicePresentation

/-!
# A full reading is forced even on a positive input
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Finset
open scoped Classical
open SeedChoice Disclosure Disclosure.Strategy
variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J]
variable {f : (I → Bool) → Bool} {g : (J → Bool) → Bool}
variable {Z : Type*} {S : Set Z} {F : (Z → Bool) → Prop}


open ParityFace

omit [Nonempty I] in
theorem positive (h : Full f) {O : Type*} (p : Strategy I O) (u : O → Bool)
    (hp : ∀ x, u (run x p).2 = f x) :
    ∃ x, f x = true ∧ ∀ i : I, i ∈ (run x p).1 := by
  obtain ⟨v,hv,ht⟩ := h
  by_contra! hn
  let miss (l : List I) (h : ∃ i : I, i ∉ l) := h.choose
  let a (x) (hx : f x = true) := miss (run x p).1 (hn x hx)
  let r (x) := if h : f x = true then ParityFace.flip (a x h) x else x
  have he (x) : run x p = run (r x) p := by
    unfold r
    split
    next hx =>
      apply agree
      intro i hi
      have hu : i ≠ a x hx := fun e => (hn x hx).choose_spec (by rw [e] at hi; exact hi)
      exact (flip_away hu x).symm
    rfl
  have hs (x) : f (r x) = f x := by rw [← hp,← hp,← he]
  have hi : Function.Involutive r := by
    intro x
    by_cases hx : f x = true
    · have hy := (hs x).trans hx
      have hmiss (l s : List I) (h : l = s) (hl : ∃ i : I, i ∉ l) (hr : ∃ i : I, i ∉ s) :
          miss l hl = miss s hr := by subst s; rfl
      have hh : a (r x) hy = a x hx :=
        hmiss _ _ (congrArg Prod.fst (he x).symm) _ _
      have h₁ : r (r x) = ParityFace.flip (a (r x) hy) (r x) := dite_eq_left hy
      rw [h₁,hh,show r x = ParityFace.flip (a x hx) x from dite_eq_left hx]
      simp
    have hh : r x = x := dite_eq_right hx
    exact (congrArg r hh).trans hh
  have hh : test v f = -test v f := by
    rw [test,← sum_neg_distrib]
    apply Fintype.sum_equiv hi.toPerm
    intro x
    change (if f x then v x else 0) = -(if f (r x) then v (r x) else 0)
    rw [hs]
    cases hx : f x <;> simp [hx,r,hv _ _]
  omega

theorem evasive (h : Once Set.univ F) {O : Type*} (p : Strategy Z O) (u : O → Prop)
    (hp : ∀ x, u (run x p).2 ↔ F x) : ∃ x, F x ∧ ∀ i : Z, i ∈ (run x p).1 := by
  obtain ⟨I,_,_,_,v,f,hi,hv,hf,ha⟩ := present h
  let e := Equiv.ofBijective v ⟨hi,Set.range_eq_univ.mp hv⟩
  have he (x : I → Bool) : decide (u (run x (rename e.symm p)).2) = f x := by
    rw [renamed]
    apply Bool.eq_iff_iff.mpr
    change decide (u (run (x ∘ e.symm) p).2) = true ↔ _
    rw [decide_eq_true_eq,hp,ha]
    have eq : x ∘ e.symm ∘ v = x := by
      change x ∘ e.symm ∘ e = x
      simp
    rw [Function.comp_assoc,eq]
  obtain ⟨x,htrue,hx⟩ := positive hf _ (fun o => decide (u o)) he
  refine ⟨x ∘ e.symm,?_,?_⟩
  · apply (hp _).mp
    rw [← he,renamed] at htrue
    exact of_decide_eq_true htrue
  intro i
  have hh := hx (e.symm i)
  rw [renamed] at hh
  simpa using hh

end Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
