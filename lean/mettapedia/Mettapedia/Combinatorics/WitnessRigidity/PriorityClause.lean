import Mettapedia.Combinatorics.WitnessRigidity.PriorityDegree

/-!
# Constraints that realize a full negative clause

A q-input clause forbidding the all-ones assignment gives every
smaller negative monomial test by pinning unused inputs. We work
with a single signed substitution of the original predicate per
clause. No additional variables enter the domain.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Priority

variable {J : Type*} [Fintype J] [DecidableEq J] {K : Type*} [Field K]
  {A D E : Finset (Finset J)} {x y : Finset J} {k d : ℕ}
variable {I : Type*} [LinearOrder I] {S : Finset I} {B : I → Finset J → Prop}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ι → Prop}
  {f : Finset ι → F} {m q : ℕ}

open Corner

def Clause (P : Finset ι → Prop) (q : ℕ) :=
  Minor P (fun z : Finset (Fin q) => ¬ univ ⊆ z)

def Instances (P : Finset ι → Prop) (B : I → Finset J → Prop) (S : Finset I) :=
  ∀ i ∈ S, Minor P (fun x => ¬ B i x)

omit [Fintype ι] [Fintype J] in
theorem Clause.restrict (h : Clause P q) (size : x.card ≤ q) :
    Minor P (fun y => ¬ x ⊆ y) := by
  classical
  obtain ⟨p,hp,r⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card x ≤ Fintype.card (Fin q) by simpa using size)
  let a (y : Finset J) := univ.filter (fun i => ∀ j : x, e j = i → j.val ∈ y)
  have read : AffineBits F a := by
    intro i
    by_cases b : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := b
      have g (y : Finset J) : e j ∈ a y ↔ j.val ∈ y := by
        simp only [a,mem_filter,mem_univ,true_and,e.injective.eq_iff,forall_eq]
      have eq (y : Finset J) : bit F (e j) (a y) = bit F j.val y := by simp [bit,g]
      simp_rw [eq]
      exact LinearForm.bit F _
    have g (y : Finset J) : i ∈ a y := mem_filter.mpr
      ⟨mem_univ _,fun j u => (b ⟨j,u⟩).elim⟩
    simpa [bit,g] using (LinearForm.const (ι := J) (1:F))
  refine ⟨fun y => p (a y),fun i => (hp i).comp read,?_⟩
  intro y
  rw [r]
  apply not_congr
  constructor
  · intro sub j hj
    exact (mem_filter.mp (sub (mem_univ _))).2 ⟨j,hj⟩ rfl
  exact fun sub _ _ => mem_filter.mpr ⟨mem_univ _,fun j _ => sub j.property⟩

omit [Fintype ι] in
theorem Clause.examples (h : Clause P q) :
    Instances P (forbidden (terms J q) D E k) univ := by
  intro i _
  have mem := face_mem (ofLex i).1.property
  exact h.restrict (mem_terms.mp (mem_inter.mp (mem_sdiff.mp mem).1).1)

omit [Fintype ι] in
theorem one_clause {a b : Finset ι} (ha : P a) (hb : ¬ P b) : Clause P 1 := by
  obtain ⟨p,r,e⟩ := pin ha hb (0 : Fin 1)
  refine ⟨p,r,fun x => ?_⟩
  rw [e]
  exact not_congr ⟨fun h i _ => Subsingleton.elim (0 : Fin 1) i ▸ h,
    fun h => h (mem_univ _)⟩

theorem two_clause (h : ¬ Closed P) (s : Stable P) : Clause P 2 := by
  have b : ¬ ∀ y, ¬ AtPoint P y := mt s.closed_iff.mpr h
  push Not at b
  obtain ⟨y,c⟩ := b
  obtain ⟨p,r,e⟩ := c.nand (0 : Fin 2) 1
  refine ⟨p,r,fun x => ?_⟩
  rw [e,Nand]
  apply not_congr
  exact ⟨fun g i _ => by fin_cases i; exact g.1; exact g.2,
    fun g => ⟨g (mem_univ _),g (mem_univ _)⟩⟩

def Captures (P : Finset ι → Prop) (q : ℕ) :=
  ∀ x, ¬ P x → ∃ g : Finset ι → F, DegreeLE g q ∧ g x ≠ 0 ∧ ∀ y, P y → g y = 0

def ExactDegree (P : Finset ι → Prop) (q : ℕ) :=
  Captures P q ∧ Clause P q

end Priority

end Mettapedia.Combinatorics.WitnessRigidity
