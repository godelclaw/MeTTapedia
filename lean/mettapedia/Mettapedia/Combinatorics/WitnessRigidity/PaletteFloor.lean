import Mettapedia.Combinatorics.WitnessRigidity.PaletteBlocking

/-!
# The linear floor and the congruence improvement
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Palette

open Lift

variable {I : Type} {Y : Type*} [AddCommGroup Y] [Module F Y] {P : Input I → Y}

theorem blocking_floor [Fintype I] (h : Quadratic P) (s : Separating P)
    (b : Blocks (changes P)) : Fintype.card I * 2 + 1 ≤ (P '' legal I).ncard ∧
      (3 ∣ (P '' legal I).ncard → Fintype.card I * 2 + 3 ≤ (P '' legal I).ncard) := by
  classical
  obtain ⟨B,hB,l,d,g⟩ := full_frame h s
  have f : (changes P).Finite := finite_image (fun x => P x-P 0)
  have z : (0 : Y) ∈ changes P := ⟨0,fun _ _ => rfl,sub_self _⟩
  have k := (blocking f b z hB l).trans (changes_count P)
  omega

theorem linear_floor (n : ℕ) (u : 3 ≤ n) : Floor Y n (n*2+1) := by
  induction n, u using Nat.le_induction with
  | base =>
    intro I _ e P h s
    exact le_trans (by decide : 3*2+1 ≤ 8) (three _ e P h s)
  | succ n m ih =>
    intro I _ e P h s
    by_contra! k
    have d : Floor Y (Fintype.card I - 1) (n*2+1) := by simpa [e] using ih
    have b := small_blocks d h s (by omega)
    have := (blocking_floor h s b).1
    omega

theorem strict_floor [Fintype I] (m : 4 ≤ Fintype.card I) (h : Quadratic P)
    (s : Separating P) (g : 3 ∣ (P '' legal I).ncard) :
    Fintype.card I * 2 + 3 ≤ (P '' legal I).ncard := by
  by_contra! n
  have b := small_blocks (Y := Y) (linear_floor (Fintype.card I - 1) (by omega)) h s (by omega)
  exact n.not_ge ((blocking_floor h s b).2 g)

theorem ten [Fintype I] (m : 4 ≤ Fintype.card I) (h : Quadratic P) (s : Separating P) :
    10 ≤ (P '' legal I).ncard := by
  have t := linear_floor _ (show 3 ≤ Fintype.card I by omega) I rfl P h s
  have u := strict_floor m h s
  omega

def lower (n : ℕ) := if n ≤ 3 then 2^n else n*2+1 + if n % 3 = 1 then 1 else 0

theorem floor (n : ℕ) : Floor Y n (lower n) := by
  by_cases a : n ≤ 3
  · simp only [lower,a,ite_true]
    interval_cases n
    · intro I _ e P h s
      classical
      have g : (P '' legal I).Nonempty := ⟨P 0,0,fun _ _ => rfl,rfl⟩
      exact (Set.ncard_pos (finite_image P)).mpr g
    · exact one
    · exact two
    exact three
  intro I _ e P h s
  have m := linear_floor n (by omega) I e P h s
  have u := strict_floor (by omega) h s
  unfold lower
  split_ifs <;> omega

end Palette
end Mettapedia.Combinatorics.WitnessRigidity
