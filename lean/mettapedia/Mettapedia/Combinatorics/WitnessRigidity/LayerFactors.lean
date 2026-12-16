import Mettapedia.Combinatorics.WitnessRigidity.ClosureTest

/-!
# Deterministic projections between evaluation tables

A projection is onto, preserves the weight of each point, and
pulls a basis function of a given degree back to a combination of
basis functions of that degree. This preserves a nonzero value
somewhere on a layer even if the remaining values are arbitrary.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LayerClosure

variable {K X Y Z : Type*} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
  {A : Table K X} {B : Table K Y} {C : Table K Z} {d : ℕ}

/-- The factor on the right can be read from the table on the left. -/
def Factor (A : Table K X) (B : Table K Y) : Prop :=
  ∃ (π : X → Y) (P : X → Y → K), Function.Surjective π ∧ (∀ x, B.wt (π x) = A.wt x) ∧
    Preserves B A P ∧ ∀ x t, B.eval (π x) t = ∑ s, A.eval x s * P s t

omit [Fintype Z] in
theorem Factor.trans (h : Factor A B) (k : Factor B C) : Factor A C := by
  obtain ⟨f,P,hf,w,hp,a⟩ := h
  obtain ⟨g,Q,hg,w',hq,b⟩ := k
  refine ⟨g ∘ f,_,hg.comp hf,fun x => (w' _).trans (w _),hq.trans hp,?_⟩
  intro x t
  rw [Function.comp_apply,b]
  simp_rw [a]
  exact (contracted (A.eval x) P (fun y => Q y t)).symm

omit [Fintype Y] in
theorem Factor.prod {W : Type*} {D : Table K W}
    (h : Factor A B) (k : Factor C D) : Factor (A ×ᵂ C) (B ×ᵂ D) := by
  obtain ⟨f,P,hf,w,hp,a⟩ := h
  obtain ⟨g,Q,hg,w',hq,b⟩ := k
  refine ⟨Prod.map f g,_,hf.prodMap hg,fun x => congrArg₂ (· + ·) (w _) (w' _),
    hp.prod hq,?_⟩
  intro x t
  exact (congrArg₂ (· * ·) (a x.1 t.1) (b x.2 t.2)).trans (independent_sum _ _ _ _).symm

omit [Fintype Y] in
theorem Factor.reindex (e : X ≃ Y) (w : ∀ x, B.wt (e x) = A.wt x)
    (i : ∀ x t, B.eval (e x) (e t) = A.eval x t) : Factor A B := by
  classical
  refine ⟨e,fun x t => if x = e.symm t then 1 else 0,e.surjective,w,?_,?_⟩
  · intro x t h
    obtain rfl : x = e.symm t := by simpa using h
    simpa using (w (e.symm t)).symm
  intro x t
  simp [mul_ite]
  simpa using i x (e.symm t)

theorem Factor.refl (A : Table K X) : Factor A A :=
  reindex (Equiv.refl X) (fun _ => rfl) (fun _ _ => rfl)

theorem Factor.assoc (A : Table K X) (B : Table K Y) (C : Table K Z) :
    Factor ((A ×ᵂ B) ×ᵂ C) (A ×ᵂ B ×ᵂ C) :=
  reindex (Equiv.prodAssoc X Y Z) (fun _ => (add_assoc _ _ _).symm)
    (fun _ _ => (mul_assoc _ _ _).symm)

theorem Factor.unassoc (A : Table K X) (B : Table K Y) (C : Table K Z) :
    Factor (A ×ᵂ B ×ᵂ C) ((A ×ᵂ B) ×ᵂ C) :=
  reindex (Equiv.prodAssoc X Y Z).symm (fun _ => add_assoc _ _ _)
    (fun _ _ => mul_assoc _ _ _)

theorem Factor.comm (A : Table K X) (B : Table K Y) :
    Factor (A ×ᵂ B) (B ×ᵂ A) :=
  reindex (Equiv.prodComm X Y) (fun _ => add_comm _ _) (fun _ _ => mul_comm _ _)

omit [Fintype X] in
theorem Factor.reindex_back (e : X ≃ Y) (w : ∀ x, B.wt (e x) = A.wt x)
    (i : ∀ x t, B.eval (e x) (e t) = A.eval x t) : Factor B A :=
  reindex e.symm (fun y => by simpa using (w (e.symm y)).symm)
    (fun y t => by simpa using (i (e.symm y) (e.symm t)).symm)

def Detect (A : Table K X) (d : ℕ) (E : Set ℕ) (j : ℕ) : Prop :=
  ∃ c, A.Bounded d c ∧ (∀ x, A.wt x ∈ E → A.apply c x = 0) ∧
    ∃ x, A.wt x = j ∧ A.apply c x ≠ 0

theorem Factor.detect {E : Set ℕ} {j : ℕ} (h : Factor A B)
    (u : Detect B d E j) : Detect A d E j := by
  obtain ⟨f,P,hf,w,hp,a⟩ := h
  obtain ⟨c,hc,z,y,hy,ne⟩ := u
  let v (s : X) := ∑ t, P s t * c t
  have he (x : X) : A.apply v x = B.apply c (f x) := by
    unfold Table.apply v
    rw [contracted]
    simp_rw [← a]
  obtain ⟨x,rfl⟩ := hf y
  refine ⟨v,?_,?_,x,(w _).symm.trans hy,by rwa [he]⟩
  · intro s hs
    apply sum_eq_zero
    intro t _
    by_cases hz : P s t = 0
    · exact mul_eq_zero_of_left hz _
    exact mul_eq_zero_of_right _ (hc _ (by rwa [← hp _ _ hz]))
  intro t ht
  rw [he,z _ (by rwa [w])]

theorem ConstantTest.detect {E : Set ℕ} {j : ℕ} (h : ConstantTest A d E j)
    (realized : ∃ x, A.wt x = j) : Detect A d E j := by
  obtain ⟨ne,c,hc,he⟩ := h
  obtain ⟨x,hx⟩ := realized
  refine ⟨c,hc,?_,x,hx,?_⟩
  · intro y hy
    have a : A.wt y ≠ j := by intro e; exact ne (e ▸ hy)
    simpa [a] using he y (Set.mem_insert_of_mem _ hy)
  rw [he _ (by rw [hx]; exact Set.mem_insert _ _),hx]
  simp

end LayerClosure

end Mettapedia.Combinatorics.WitnessRigidity
