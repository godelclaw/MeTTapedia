import Mettapedia.Combinatorics.WitnessRigidity.PriorityLanguage

/-!
# Sharp worst cases for the first k failures

Count original names retained, on the full Boolean cube. With a
satisfiability promise the constant monomial disappears. The two
bounds are attained even with negative clauses alone.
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

def costs (P : Finset ι → Prop) (J : Type*) (k : ℕ) (sat : Bool) : Set ℕ :=
  {z | ∃ (I : Type) (ord : LinearOrder I),
    letI := ord
    ∃ (B : I → Finset J → Prop) (S : Finset I), Instances P B S ∧
      (sat = true → (solutions B Set.univ S).Nonempty) ∧ (core B Set.univ k S).card = z}

theorem Captures.upper (h : Captures P q) (g : Instances P B S) (k : ℕ) {sat : Bool}
    (promise : sat = true → (solutions B Set.univ S).Nonempty) :
    (core B Set.univ k S).card ≤ k * ((terms J q).card - sat.toNat) := by
  have t := (h.certifies g Set.univ).gap k
  rw [term_rank] at t
  cases sat with
  | false =>
    rw [Bool.toNat_false,Nat.sub_zero]
    exact (Nat.le_add_right ..).trans t
  | true =>
    obtain ⟨x,hx⟩ := promise rfl
    have one : (fun _ : Finset J => (1:F)) ∈ space F (terms J q) := by
      rw [term_space]
      exact Observation.constant _
    have a := Nat.mul_le_mul_left k (rankOn_pos hx one)
    rw [mul_one] at a
    rw [Bool.toNat_true,Nat.mul_sub,mul_one]
    exact Nat.le_sub_of_add_le ((Nat.add_le_add_left a _).trans t)

omit [Fintype ι] in
theorem Clause.realizes (h : Clause P q) (hq : 0 < q) (J : Type*) [Fintype J] [DecidableEq J]
    (sat : Bool) (p : 0 < k) :
    k * ((terms J q).card - sat.toNat) ∈ costs P J k sat := by
  let E : Finset (Finset J) := if sat then {∅} else ∅
  have down : Downward E := by
    intro x y hx sub
    cases sat
    · simp [E] at hx
    · simp [E] at hx ⊢
      exact Subset.antisymm (hx ▸ sub) (empty_subset _)
  have gen : Generated (terms J q) univ E := by
    refine ⟨subset_univ _,fun x _ hx => ?_⟩
    cases sat
    · exact ⟨∅,by simp,empty_subset _,by simp [E]⟩
    simp [E] at hx
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hx
    exact ⟨{i},by simpa using (show 1 ≤ q by omega),singleton_subset_iff.mpr hi,by simp [E]⟩
  have all : Downward (univ : Finset (Finset J)) := fun _ _ _ _ => mem_univ _
  obtain ⟨allowed,eq,full⟩ := h.sharp gen all down p
  let b := forbidden (terms J q) univ E k
  refine ⟨Listed (terms J q) univ E k,inferInstance,b,univ,allowed,?_,?_⟩
  · intro hs
    have r : solutions b Set.univ univ = ↑E := by simpa [b] using eq
    rw [r]
    exact ⟨∅,by simp [E,hs]⟩
  have z := full _ (preserves_core (B := b) (D := ↑(univ : Finset (Finset J)))
    (S := univ) (k := k))
  have sub : E ⊆ terms J q := by
    intro x hx
    cases sat
    · simp [E] at hx
    · simp [E] at hx
      simp [hx]
  have size : E.card = sat.toNat := by cases sat <;> simp [E]
  simpa only [inter_univ,card_sdiff_of_subset sub,size,coe_univ] using z

theorem ExactDegree.maximum (h : ExactDegree P q) (hq : 0 < q) (J : Type*) [Fintype J]
    [DecidableEq J] (sat : Bool) (p : 0 < k) :
    IsGreatest (costs P J k sat) (k * ((terms J q).card - sat.toNat)) := by
  refine ⟨h.2.realizes hq J sat p,?_⟩
  rintro _ ⟨I,ord,B,S,g,promise,rfl⟩
  exact h.1.upper g k promise

/-- The nonconstant hypothesis excludes the two constant predicates.
The flag true limits the class to satisfiable instances. -/
theorem maximum_dichotomy (h : DegreeLE f d) (hn : Fintype.card ι = d+m)
    (t : 2 * weight f ≤ 3 * 2^m) (live : Nonconstant (fun x => f x ≠ 0))
    (J : Type*) [Fintype J] [DecidableEq J] (sat : Bool) (p : 0 < k) :
    let R := fun x => f x ≠ 0
    let n := Fintype.card J
    (Closed R ∧ IsGreatest (costs R J k sat) (k * (1+n-sat.toNat))) ∨
    (¬ Closed R ∧ IsGreatest (costs R J k sat) (k * (1+n+n.choose 2-sat.toNat))) := by
  rcases exact_degree h hn t live with ⟨b,a⟩|⟨b,a⟩
  · exact Or.inl ⟨b,by simpa only [linear_size] using a.maximum (by decide) J sat p⟩
  exact Or.inr ⟨b,by simpa only [quadratic_size] using a.maximum (by decide) J sat p⟩

theorem maximum_strict (h : DegreeLE f d) (hf : Indicator f) (hn : Fintype.card ι = d+m)
    (t : 2 * weight f < 3 * 2^m) (live : Nonconstant (fun x => f x ≠ 0))
    (J : Type*) [Fintype J] [DecidableEq J] (sat : Bool) (p : 0 < k) :
    IsGreatest (costs (fun x => f x ≠ 0) J k sat) (k * (1 + Fintype.card J - sat.toNat)) := by
  simpa only [linear_size] using (exact_indicator h hf hn t live).maximum (by decide) J sat p

end Priority

end Mettapedia.Combinatorics.WitnessRigidity
