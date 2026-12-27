import Mettapedia.Combinatorics.WitnessRigidity.CommonItemExact

/-!
# Pivotal players in a public binary protocol
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PublicBits
open Finset CommonItem
open scoped Classical

variable {I U : Type*} [DecidableEq I]

/-- Every public transcript determines the next player and its arbitrary local test. -/
inductive Tree (I U : Type*) where
  | leaf (answer : Prop)
  | ask (i : I) (test : Letter U → Bool) (next : Bool → Tree I U)

def Tree.depth : Tree I U → ℕ
  | .leaf _ => 0
  | .ask _ _ next => max (next false).depth (next true).depth + 1

def Tree.value : Tree I U → Input I U → Prop
  | .leaf b, _ => b
  | .ask i f next, x => (next (f (x i))).value x

omit [DecidableEq I] in
theorem child (i : I) (f : Letter U → Bool) (next : Bool → Tree I U) (v : Bool) :
    (next v).depth < (Tree.ask i f next).depth := by
  rw [Tree.depth]
  cases v <;> omega

/-- At input x the answer changes if any one player in s switches to its
specified alternative. -/
def Pivotal (t : Tree I U) (s : Finset I) (x v : Input I U) :=
  ∀ i ∈ s, t.value x ≠ t.value (Function.update x i (v i))

variable {s : Finset I} {x y v : Input I U} {i : I}
  {f : Letter U → Bool} {next : Bool → Tree I U}

theorem inherit_other (h : Pivotal (.ask i f next) s x v) :
    Pivotal (next (f (x i))) (s.erase i) x v := by
  intro j hj
  obtain ⟨ne,mem⟩ := mem_erase.mp hj
  simpa only [Tree.value,Function.update_of_ne ne.symm] using h j mem

theorem inherit_same (h : Pivotal (.ask i f next) s x v) (eq : f (v i) = f (x i)) :
    Pivotal (next (f (x i))) s x v := by
  intro j hj
  by_cases ne : j = i
  · subst j
    simpa only [Tree.value,Function.update_self,eq] using h i hj
  exact inherit_other h j (mem_erase.mpr ⟨ne,hj⟩)

theorem sensitivity {t : Tree I U} (h : Pivotal t s x v) : s.card ≤ t.depth := by
  induction t generalizing s with
  | leaf b =>
    have e : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => h i hi rfl)
    simp [e]
  | ask i f next ih =>
    have a := ih _ (inherit_other h)
    have b := child i f next (f (x i))
    have c : s.card - 1 ≤ (s.erase i).card := pred_card_le_card_erase
    omega

/-- With no bit to spare, two inputs having a common pivotal alternative at
each of these players must follow the same transcript. Any mixture has the
same output, even away from the inputs used to prove sensitivity. -/
theorem tight {t : Tree I U} (a : Pivotal t s x v) (b : Pivotal t s y v)
    (bound : t.depth ≤ s.card) (z : Input I U) (mix : ∀ i, z i = x i ∨ z i = y i) :
    t.value z = t.value x := by
  induction t generalizing s with
  | leaf b => rfl
  | ask i f next ih =>
    have ex : f (v i) ≠ f (x i) := by
      intro e
      exact (child i f next (f (x i))).not_ge (bound.trans (sensitivity (inherit_same a e)))
    have ey : f (v i) ≠ f (y i) := by
      intro e
      exact (child i f next (f (y i))).not_ge (bound.trans (sensitivity (inherit_same b e)))
    have eq : f (y i) = f (x i) := by
      cases h : f (v i) <;> cases j : f (x i) <;> cases k : f (y i) <;>
        simp_all only [ne_eq,not_true_eq_false,Bool.false_eq_true,Bool.true_eq_false]
    have ez : f (z i) = f (x i) := by
      rcases mix i with h|h
      · rw [h]
      rw [h,eq]
    have d := child i f next (f (x i))
    have c : s.card - 1 ≤ (s.erase i).card := pred_card_le_card_erase
    have e := inherit_other b
    rw [eq] at e
    rw [Tree.value,Tree.value,ez]
    exact ih _ (inherit_other a) e (by omega)

end Mettapedia.Combinatorics.WitnessRigidity.PublicBits
