import Mettapedia.Combinatorics.WitnessRigidity.MassFrame

/-!
# A direction with a nonzero square supplies two units
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset Module
open scoped Classical
open Jet

variable {Y : Type*}

theorem over_rows (g : P → Y)
    (u : ∀ s : F, 2 ≤ #(univ.image (fun t : F => g ![s,t]))) :
    Plan g 2 := by
  let f (s t : F) := g ![s,t]
  let μ (x : P) := share (f (x 0)) (x 1) / 3
  have pos (x : P) : 0 ≤ μ x := div_nonneg (share_pos _ _).le (by norm_num)
  refine ⟨μ,pos,?_,?_⟩
  · intro y
    rw [sum_filter,plane_sum_eq]
    have l (s : F) : ∑ t : F, (if g ![s,t] = y then μ ![s,t] else 0) ≤ 1/3 := by
      rw [← sum_filter]
      change ∑ t ∈ cell (f s) y, share (f s) t / 3 ≤ _
      simp_rw [div_eq_mul_inv]
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (exhaust (f s) y) (by norm_num)
    exact (sum_le_sum (s := univ) (fun s _ => l s)).trans (by
      rw [sum_const,card_univ,size];norm_num)
  have r (s : F) (z : Y) : #(cell (f s) z) ≤ 2 := by
    by_contra! p
    have q : cell (f s) z = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,size];exact p)
    have t : univ.image (f s) ⊆ {z} := by
      intro y a
      obtain ⟨i,_,rfl⟩ := mem_image.mp a
      exact mem_singleton.mpr (in_cell.mp (show i ∈ cell (f s) z by rw [q];simp))
    have l := (u s).trans (card_le_card t)
    simp at l
  rw [show (2 : ℚ) = 3^2 * (2/9 : ℚ) by norm_num]
  apply balanced (by norm_num)
  · intro i
    have o := share_min (f (i 0)) (r (i 0)) (i 1)
    norm_num at o
    unfold μ
    linarith
  · intro i
    unfold μ
    linarith [share_max (f (i 0)) (i 1)]
  rw [plane_sum_eq]
  have j (s : F) : 2/3 ≤ ∑ t : F, μ ![s,t] := by
    change 2/3 ≤ ∑ t, share (f s) t / 3
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul,mass]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast u s) (by norm_num)
  exact le_trans (by rw [sum_const,card_univ,size];norm_num)
    (sum_le_sum (s := univ) fun s _ => j s)

theorem any_square {H : Form} (L : P →ₗ[F] P) {v : P} (t : H v v ≠ 0) :
    Plan (Plane.quad L H) 2 := by
  have i : v ≠ 0 := by intro e; simp [e] at t
  have b : ¬ (⊤ : Submodule F P) ≤ Submodule.span F {v} := by
    intro q
    have l := Submodule.finrank_mono q
    rw [finrank_top,finrank_span_singleton i] at l
    simp [P,Point] at l
  obtain ⟨u,_,d⟩ := Set.not_subset.mp (show ¬ ((⊤ : Submodule F P) : Set P) ⊆
    (Submodule.span F {v} : Set P) from b)
  have n : u ≠ 0 := by intro e; apply d; rw [e]; exact Submodule.zero_mem _
  have q : v ∉ Submodule.span F {u} := by
    intro e
    obtain ⟨c,r⟩ := Submodule.mem_span_singleton.mp e
    have z : c ≠ 0 := by intro h; rw [h,zero_smul] at r; exact i r.symm
    exact d (Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [← r, inv_smul_smul₀ z]⟩)
  obtain ⟨B,h⟩ := axes n q
  let _ : DecidableEq P := Classical.typeDecidableEq _
  apply Plan.transport B.toEquiv
  apply over_rows
  intro s
  apply Plane.square (a := Plane.quad L H (s • u)) (v := Plane.shift L H (s • u) v) _ t
  intro l
  refine mem_image.mpr ⟨l,mem_univ _,?_⟩
  change Plane.quad L H (B ![s,l]) = _
  rw [h]
  exact Plane.expand L H _ _ l

end Mettapedia.Combinatorics.WitnessRigidity.Mass
