import Mettapedia.Combinatorics.WitnessRigidity.AliasGrowthStages

/-!
# Testing a block of equal bits before continuing
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
open Finset CrossRead ResidualMemory
open scoped Classical

noncomputable section

variable {X I A : Type*} {S T : Finset (Test X)} {f : Test X} {i : I} {V : Finset I}
variable {e : I → X}

def check (e : I → X) (f : Test X) (V : Finset I) (d : Bool) : Test X :=
  fun x => (∀ i ∈ V, x (e i) = d) ∧ f x

theorem check_split (he : Function.Injective e) (hf : independent e f) (hi : i ∉ V)
    (a d : Bool) :
    fixBit (check e f (insert i V) a) (e i) d =
      if d = a then check e f V a else (fun _ => False) := by
  funext x
  have hh (j : I) (hj : j ∈ V) :
      Function.update x (e i) d (e j) = x (e j) :=
    Function.update_of_ne (he.ne (show j ≠ i by grind)) _ _
  unfold fixBit check
  rw [forall_mem_insert,Function.update_self,hf.apply]
  by_cases hd : d = a
  · rw [ite_eq_left hd,eq_true hd,true_and]
    apply propext
    exact and_congr (forall_congr' fun j => forall_congr' fun hj => by rw [hh j hj]) Iff.rfl
  · simp [hd]

theorem check_layer (hs : Closed (I := X) ↑S) (hz : (fun _ => False) ∈ S)
    (hf : f ∈ S) (he : Function.Injective e) (ho : independent e f) (V : Finset I) :
    ∃ T : Finset (Test X), S ⊆ T ∧ Closed (I := X) ↑T ∧
      (∀ a, check e f V a ∈ T) ∧ T.card ≤ S.card + V.card*2 := by
  apply stages hs (check e f) _ _ V
  · intro a
    rwa [show check e f ∅ a = f by ext x; simp [check]]
  · intro W i hi a
    refine ⟨e i,fun d => ?_⟩
    rw [check_split he ho hi]
    split
    · exact .inr ⟨a,rfl⟩
    · exact .inl hz

theorem independent.check {J : Type*} {u : J → X} {d : Bool}
    (ho : independent u f) (hne : ∀ i j, e i ≠ u j) :
    independent u (check e f V d) := by
  intro j b
  funext x
  have hh (i : I) : Function.update x (u j) b (e i) = x (e i) :=
    Function.update_of_ne (hne i j) _ _
  simp only [fixBit,AliasGrowth.check,ho.apply,hh]

end

end Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
