import Mettapedia.Combinatorics.WitnessRigidity.MassShare

/-!
# One allocation for nonconstant readings and polynomially bounded fibres
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset
open scoped Classical
open Jet

variable {Y Z : Type*} {n k : ℕ}

theorem Funds.scale {μ : Point n → ℚ} {a b : ℚ} (h : Funds μ a)
    (u : 0 ≤ b) : Funds (fun x => μ x * b) (a*b) := by
  intro p z
  have v := mul_le_mul_of_nonneg_right (h p z) u
  rw [sum_mul] at v
  rw [mul_right_comm a]
  exact v.trans_eq (sum_congr rfl fun x _ => mul_right_comm _ _ _)

theorem Shared.constant {f : Point n → Y} (h : Shared f)
    (g : Point (n+k) → Z) (read : Z → Y)
    (old : ∀ x t, read (g (join x t)) = f x)
    (ν : Point n → Point k → ℚ) (u : ∀ x t, 0 ≤ ν x t)
    (cap : ∀ x, Budget (g ∘ join x) (ν x))
    (loc : ∀ x, Returns (ν x) (2^k)) : Shared g := by
  refine h.lift g read old ν u cap (fun _ => 2^k) loc ?_
  intro μ _ a
  rw [pow_add]
  exact a.scale (by positivity)

theorem trit {f : Point 1 → Y} (t : 2 ≤ #(univ.image f)) : Returns (share f) 2 := by
  have b (y : Y) : #(cell f y) ≤ 2 := by
    by_contra! p
    have r : cell f y = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_univ,show Fintype.card (Point 1) = 3 by simp [Point]];exact p)
    have s : univ.image f ⊆ {y} := by
      intro z a
      obtain ⟨i,_,rfl⟩ := mem_image.mp a
      exact mem_singleton.mpr (mem_filter.mp (show i ∈ cell f y by rw [r];simp)).2
    have e := t.trans (card_le_card s)
    simp at e
  rw [show (2:ℚ) = 3^1 * (2/3:ℚ) by norm_num]
  apply enough _ (by norm_num)
  · intro i
    have e := share_min f b i
    norm_num at e
    linarith
  · intro i; linarith [share_max f i]
  norm_num; exact_mod_cast t

theorem Shared.trit {f : Point n → Y} (h : Shared f)
    (g : Point (n+1) → Z) (read : Z → Y)
    (old : ∀ x t, read (g (join x t)) = f x)
    (two : ∀ x : Point n, 2 ≤ #(univ.image (g ∘ join x))) : Shared g := by
  apply h.constant g read old (fun x => share (g ∘ join x))
  · exact fun _ _ => (share_pos _ _).le
  · exact fun _ => exhaust _
  intro x
  rw [pow_one]
  exact Mass.trit (two x)

theorem Shared.batch {f : Point n → Y} (h : Shared f)
    (g : Point (n+k) → Z) (read : Z → Y)
    (old : ∀ x t, read (g (join x t)) = f x)
    {r : Test n} (nz : r ≠ 0) (deg : r.totalDegree ≤ k) (c : Covers g r) : Shared g := by
  apply h.lift g read old (fun x _ => score r x) (fun x _ => (score_pos r x).le)
    _ (fun x => 3^k * score r x) (fun x => uniform _ (score_pos r x).le)
  · intro μ a v
    have e := (v.mul a (by positivity) nz deg).scale (show (0:ℚ) ≤ 3^k by positivity)
    rw [mul_assoc,rate,← mul_pow, show (2/3:ℚ)*3 = 2 by norm_num,← pow_add] at e
    convert e using 1
    ext x
    ring
  intro x z
  obtain ⟨d,y,e⟩ := least nz x
  have t := c x z d y
  rw [e] at t
  rw [sum_const,nsmul_eq_mul]
  exact t

end Mettapedia.Combinatorics.WitnessRigidity.Mass
