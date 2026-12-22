import Mettapedia.Combinatorics.WitnessRigidity.PeirceUnits

/-!
# Completing the square and counting in a single factor
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Peirce
open Finset Module
open scoped Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {P : V →ₗ[K] V →ₗ[K] V} {S : Submodule K V} {x y e : V}

variable [Fintype V] [NeZero (2 : K)]

theorem Laws.square_le (h : Laws P) (a : Identity P S e) :
    #((points S).image fun x => P x x) ≤ #((points S).image (value P)) := by
  let g (y : V) := e + (y+y) + (y+y)
  have sub : ((points S).image fun x => P x x) ⊆ ((points S).image (value P)).image g := by
    intro b i
    obtain ⟨x,j,rfl⟩ := mem_image.mp i
    let u := (2:K)⁻¹ • (x-e)
    have k := S.smul_mem (2:K)⁻¹ (S.sub_mem (mem_points.mp j) a.1)
    have r : x = e + (u+u) := by
      rw [← two_smul K u,show (2:K) • u = x-e from smul_inv_smul₀ two_ne_zero _]
      abel
    refine mem_image.mpr ⟨_,mem_image_of_mem _ (mem_points.mpr k),?_⟩
    change g (value P u) = P x x
    conv => rhs; rw [r]
    simp only [g,value,map_add,LinearMap.add_apply,h.swap u e,a.2 e a.1,a.2 u k]
    abel
  exact (card_le_card sub).trans card_image_le

theorem Laws.local_count [Fintype K] (h : Laws P) (c : Closed P S) (w : Whole P S)
    (a : Identity P S e) (n : e ≠ 0) :
    let q := Fintype.card K
    let D := #(points S)
    q * D + 2*q ≤ 2*q * #((points S).image (value P)) + D := by
  intro q D
  have t := (h.square_count c w a n).trans (Nat.mul_le_mul_left 2 (h.square_le a))
  have b := h.singular_count c w a
  have s : #(bad P S) + #(good P S) = D :=
    card_filter_add_card_filter_not (s := points S) (Singular P S)
  unfold q D
  unfold D at s
  nlinarith only [b,congrArg (Fintype.card K * ·) s,Nat.mul_le_mul_left (Fintype.card K) t]

theorem steps {q t : ℕ} (a : 3 ≤ q) (b : 2*t ≤ q+1) (m : ℕ) :
    2*q*t^m + q^m ≤ q*q^m + 2*q := by
  cases m with
  | zero => simp;omega
  | succ m =>
    induction m with
    | zero =>
      change 2*q*t^1 + q^1 ≤ q*q^1 + 2*q
      rw [pow_one,pow_one]
      nlinarith
    | succ m ih =>
      have u : q ≤ q^(m+1) := by
        simpa using Nat.pow_le_pow_right (show 0 < q by omega) (show 1 ≤ m+1 by omega)
      have l : q * t + q ≤ q * q + t := by nlinarith
      have v : q*t + q + 2*t ≤ q*q + t + 2 := by nlinarith
      have z := Nat.mul_le_mul_left t ih
      rw [pow_succ q (m+1),pow_succ t (m+1)]
      obtain ⟨r,k⟩ := Nat.exists_eq_add_of_le u
      rw [k] at z ⊢
      nlinarith only [z,Nat.mul_le_mul_left q v,Nat.mul_le_mul_left r l]

theorem Laws.unsplit [Fintype K] (h : Laws P) (c : Closed P S) (w : Whole P S)
    (a : 3 ≤ Fintype.card K) {t : ℕ} (b : 2*t ≤ Fintype.card K + 1) :
    t ^ finrank K S ≤ #((points S).image (value P)) := by
  rcases h.alternative c w with i|⟨e,j,k⟩
  · rw [card_image_iff.mpr (fun _ x _ y => i (mem_points.mp x) (mem_points.mp y)), size]
    exact Nat.pow_le_pow_left (by omega) _
  have z := h.local_count c w j k
  dsimp only at z
  rw [size] at z
  have p := steps a b (finrank K S)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * Fintype.card K by omega)
  omega

end Mettapedia.Combinatorics.WitnessRigidity.Peirce
