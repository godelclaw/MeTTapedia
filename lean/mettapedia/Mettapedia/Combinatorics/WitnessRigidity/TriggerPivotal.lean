import Mettapedia.Combinatorics.WitnessRigidity.TriggerSigns

/-!
# The exact gain from coupling one site
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}
variable {P Q : Finset I → Prop}

def joint (P Q : Finset I → Prop) (U : Finset I) (x : Pair I) :=
  P (active x) ∧ Q (other U x)

def score (S : Finset I) (P Q : Finset I → Prop) (U : Finset I) :=
  tally S (joint P Q U)

def Pivot (P : Finset I → Prop) (i : I) (T : Finset I) :=
  P T ∧ ¬ P (insert i T)

def Uses (S : Finset I) (P : Finset I → Prop) (i : I) :=
  ∃ E ⊆ S, i ∉ E ∧ Pivot P i E

theorem gain_identity (p p' q q' : Prop) (hp : p' → p) (hq : q' → q) :
    mark (p ∧ q) + mark (p' ∧ q') + mark (p ∧ q) =
      mark (p ∧ q) + mark (p' ∧ q) + mark (p ∧ q') +
        mark ((p ∧ ¬p') ∧ (q ∧ ¬q')) := by
  by_cases a : p <;> by_cases b : q <;> by_cases c : p' <;> by_cases d : q' <;>
    simp_all [mark]

theorem line_gain (hp : Antitone P) (hq : Antitone Q) (hx : x i = none) (hi : i ∉ U) :
    line (joint P Q (insert i U)) i x =
      line (joint P Q U) i x + mark (Pivot P i (active x) ∧ Pivot Q i (other U x)) := by
  simp only [line,joint,active_put hx,other_put hx,other_insert hx]
  simpa [hi,Pivot] using gain_identity (P (active x)) (P (insert i (active x)))
    (Q (other U x)) (Q (insert i (other U x)))
    (hp (subset_insert _ _)) (hq (subset_insert _ _))

theorem gain (hp : Antitone P) (hq : Antitone Q) (hs : i ∈ S) (hi : i ∉ U) :
    score S P Q (insert i U) = score S P Q U +
      ∑ x ∈ cube (S.erase i), mark (Pivot P i (active x) ∧ Pivot Q i (other U x)) := by
  have he (f : Pair I → Prop) :
      tally S f = ∑ x ∈ cube (S.erase i), line f i x := by
    simpa only [insert_erase hs] using count_lines (notMem_erase i S) f
  rw [score,score,he,he,← sum_add_distrib]
  exact sum_congr rfl fun x hx => line_gain hp hq (mem_cube.mp hx _ (notMem_erase _ _)) hi

omit [Fintype I] in
theorem spread {R : Finset I → Prop} (hu : U ⊆ T) (hr : R U)
    (step : ∀ i ∈ T, ∀ V, i ∉ V → R V → R (insert i V)) : R T := by
  have hh (W : Finset I) (hw : W ⊆ T) : R (W ∪ U) := by
    induction W using Finset.induction_on with
    | empty => simpa
    | @insert i W hi ih =>
      rw [insert_union]
      have he := ih ((subset_insert _ _).trans hw)
      by_cases h : i ∈ W ∪ U
      · rwa [insert_eq_of_mem h]
      exact step i (hw (mem_insert_self _ _)) _ h he
  simpa only [union_eq_left.mpr hu] using hh T (Subset.refl _)

theorem increase (hp : Antitone P) (hq : Antitone Q) (hu : U ⊆ T) (ht : T ⊆ S) :
    score S P Q U ≤ score S P Q T := by
  refine spread (R := fun V => score S P Q U ≤ score S P Q V) hu le_rfl ?_
  intro i hi V hv h
  rw [gain hp hq (ht hi) hv]
  exact h.trans (Nat.le_add_right _ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
