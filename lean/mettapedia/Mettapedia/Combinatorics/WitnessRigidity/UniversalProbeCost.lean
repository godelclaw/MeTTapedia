import Mettapedia.Combinatorics.WitnessRigidity.UniversalProbeParameters

/-!
# How many linear measurements and how many point evaluations are necessary
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn LocalProbe Module
variable {I U T : Type*} [DecidableEq I] [Fintype I] {k : T → Word I → F}

def points (q : T → Word I) (t : T) (x : Word I) : F := if x = q t then 1 else 0

theorem at_point {Y : Type*} [AddCommGroup Y] [Module F Y] (q : T → Word I) (p : Word I → Y)
    (t : T) : observe (points q) p t = p (q t) := by
  simp [observe,points,ite_smul]

variable [Fintype T]

theorem lower (s : sufficient k) : dimension (Fintype.card I) ≤ Fintype.card T := by
  have i : Function.Injective (fun p => observe k (polynomial (coordinates I) 0 p)) :=
    fun _ _ h => recover _ s h
  have c := Fintype.card_le_of_injective _ i
  rw [data_size,Fintype.card_fun,ZMod.card] at c
  by_contra! h
  exact (not_lt.mpr c) (Nat.pow_lt_pow_right (by decide) h)

theorem count_values [Nonempty T] (q : T → Word I) (s : sufficient (points q)) :
    dimension (Fintype.card I) + 1 ≤ Fintype.card T := by
  have i : Function.Injective
      (fun p : Data (Fin (2*Fintype.card I)) × F =>
        observe (points q) (polynomial (coordinates I) p.2 p.1)) := by
    rintro ⟨p,a⟩ ⟨r,c⟩ h
    obtain rfl : p = r := recover (coordinates I) s (a := a) (c := c) h
    obtain ⟨t⟩ := ‹Nonempty T›
    have e := congrFun h t
    simp only [at_point,polynomial,eval] at e
    exact Prod.ext rfl (add_right_cancel (add_right_cancel e))
  have c := Fintype.card_le_of_injective _ i
  rw [Fintype.card_prod,data_size,Fintype.card_fun,ZMod.card,← pow_succ] at c
  by_contra! h
  exact (not_lt.mpr c) (Nat.pow_lt_pow_right (by decide) h)

theorem value_lower [Nonempty I] {q : T → Word I} (s : sufficient (points q)) :
    dimension (Fintype.card I) + 1 ≤ Fintype.card T := by
  have h := lower s
  have n := Fintype.card_pos (α := I)
  unfold dimension at h
  have := Fintype.card_pos_iff.mp (show 0 < Fintype.card T by omega)
  exact count_values q s

end Mettapedia.Combinatorics.WitnessRigidity.UniversalProbe
