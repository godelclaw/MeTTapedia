import Mettapedia.Combinatorics.WitnessRigidity.AliasGrowthStages

/-!
# Compiling a finite commutative sum under a fresh set of probes
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
open Finset CrossRead ResidualMemory
open scoped Classical

noncomputable section

variable {X I A : Type*} {S T : Finset (Test X)} {f : Test X} {i : I} {V : Finset I}
variable {e : I → X}

variable [AddCommMonoid A] {F : A → Test X}

def accumulate (e : I → X) (w : I → A) (F : A → Test X) (V : Finset I) (a : A) : Test X :=
  fun x => F (a + ∑ i ∈ V, if x (e i) then w i else 0) x

theorem acc_split (he : Function.Injective e) (hf : ∀ a, independent e (F a)) (hi : i ∉ V)
    (w : I → A) (a : A) (d : Bool) :
    fixBit (accumulate e w F (insert i V) a) (e i) d =
      accumulate e w F V (a + if d then w i else 0) := by
  funext x
  have hh (j : I) (hj : j ∈ V) :
      Function.update x (e i) d (e j) = x (e j) :=
    Function.update_of_ne (he.ne (show j ≠ i by grind)) _ _
  have hs : (∑ j ∈ V, if Function.update x (e i) d (e j) then w j else 0) =
      ∑ j ∈ V, if x (e j) then w j else 0 := by
    exact sum_congr rfl fun j hj => by rw [hh j hj]
  unfold fixBit accumulate
  rw [sum_insert hi,hs,Function.update_self,← add_assoc,(hf _).apply]

theorem acc_layer [Fintype A] (hs : Closed (I := X) ↑S)
    (hf : ∀ a, F a ∈ S) (he : Function.Injective e) (ho : ∀ a, independent e (F a))
    (w : I → A) (V : Finset I) :
    ∃ T : Finset (Test X), S ⊆ T ∧ Closed (I := X) ↑T ∧
      (∀ a, accumulate e w F V a ∈ T) ∧ T.card ≤ S.card + V.card * Fintype.card A := by
  apply stages hs (accumulate e w F) _ _ V
  · intro a
    rw [show accumulate e w F ∅ a = F a by funext x; simp [accumulate]]
    exact hf a
  · intro W i hi a
    exact ⟨e i,fun d => .inr ⟨_,(acc_split he ho hi w a d).symm⟩⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
