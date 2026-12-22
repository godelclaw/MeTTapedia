import Mettapedia.Combinatorics.WitnessRigidity.TrioCells

/-!
# Only quadratic tests can reduce the full price of seven
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Trio
open Finset
open scoped Classical
open Jet Mass Tensor Minor

variable {Y : Type*} {f : Point 2 → Y}

theorem envelope (size : #(univ.image f) = 7) (j r : ℕ) (b : Point 2 → ℕ)
    (e : 3 * (∑ i, b i) ≤ 3^2 * (3*j+r)) :
    (7 - 2*(r:ℚ)) * pay j ≤ ∑ i, share f i * pay (b i) := by
  have t := tangent_sum (μ := share f) (c := share f) (t := 2/3) j r b e
    (fun x => (share_pos _ _).le) (by norm_num)
    (fun x => by linarith [share_max f x]) (fun x => by linarith [low size x])
    (fun x => le_rfl) (fun x => by linarith [share_max f x])
  rw [Mass.mass,size] at t
  convert t using 2
  push_cast
  ring

theorem relaxed (size : #(univ.image f) = 7) {a : ℚ} (l : a ≤ 7)
    {p : Test 2} (z : p ≠ 0) (u : p.totalDegree = 2 → a ≤ 27/4) :
    a * rate p.totalDegree ≤ ∑ x, share f x * score p x := by
  obtain ⟨j,r,h,v⟩ : ∃ j r : ℕ, r < 3 ∧ p.totalDegree = 3*j+r :=
    ⟨p.totalDegree / 3,p.totalDegree % 3,Nat.mod_lt _ (by decide), (Nat.div_add_mod _ _).symm⟩
  have t := total_order z
  rw [v] at t
  refine le_trans ?_ (envelope size j r (ord p) t)
  rw [v,rate_add,mul_comm (rate (3*j)),← mul_assoc]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl|rfl|rfl
  · norm_num [show rate 0 = 1 by simp [rate]]
    exact mul_le_mul l (discount j) (rate_pos _).le (by norm_num [pay])
  · refine mul_le_mul ?_ (discount j) (rate_pos _).le (by norm_num [pay])
    norm_num [rate]
    linarith
  cases j with
  | zero =>
    have g := u (by omega)
    norm_num [rate,pay]
    linarith
  | succ j =>
    rw [mul_add,mul_one,rate_add,pay_add,mul_comm (rate (3*j)),mul_comm (pay j),← mul_assoc,← mul_assoc]
    refine mul_le_mul ?_ (discount j) (rate_pos _).le (by norm_num [pay])
    norm_num [rate,pay]
    linarith

theorem minimum (size : #(univ.image f) = 7) : Supports f (27/4) :=
  ⟨share f,fun _ => (share_pos _ _).le,exhaust f,
    fun _ z => relaxed size (by norm_num) z (fun _ => le_rfl)⟩

end Mettapedia.Combinatorics.WitnessRigidity.Trio
