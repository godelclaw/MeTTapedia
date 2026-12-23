import Mettapedia.Combinatorics.WitnessRigidity.ResamplingTrial

/-!
# Costs of records with a common reading
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Resampling
open Finset Real Orbit

variable {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]
  {S : Finset A} {K : A → Finset B} {f : B → C}

omit [DecidableEq B] [DecidableEq C] in
theorem Code.sections {R : Finset (A × B)} {l : A → ℝ} {m : A → B → ℝ}
    (h : Code S l) (a : ∀ t ∈ R, t.1 ∈ S ∧ t.2 ∈ K t.1)
    (b : ∀ x ∈ S, Code (K x) (m x)) :
    Code R (fun t => l t.1 + m t.1 t.2) := by
  apply h.branch (m := fun t => m t.1 t.2) Prod.fst (fun t ht => (a t ht).1)
  intro x hx
  have eq (t : A × B) (ht : t ∈ R.filter fun t => t.1 = x) := (mem_filter.mp ht).2
  apply Code.mono ((b x hx).pull Prod.snd ?_ ?_)
  · intro t ht
    rw [eq t ht]
  · intro t ht
    rw [← eq t ht]
    exact (a t (mem_filter.mp ht).1).2
  · intro t ht u hu e
    exact Prod.ext ((eq t ht).trans (eq u hu).symm) e

omit [DecidableEq A] [DecidableEq B] in
theorem report (S : Finset B) (f : B → C) :
    Code S (fun y => log #(S.image f) + log #(cell S f (f y))) := by
  apply (Code.size (S := S.image f) le_rfl).branch (m := fun y => log #(cell S f (f y)))
    f (fun y hy => mem_image_of_mem f hy)
  intro c _
  apply (Code.size (n := #(cell S f c)) le_rfl).mono
  intro y hy
  rw [(mem_filter.mp hy).2]

omit [DecidableEq A] in
theorem report_pair (S : Finset B) (f : B → C) :
    Code (same S f) (fun p => log #(S.image f) + 2 * log #(cell S f (f p.1))) := by
  have h := Code.sections (R := same S f) (K := fun y => cell S f (f y))
    (m := fun y _ => log #(cell S f (f y))) (report S f)
    (fun p hp => by
      obtain ⟨i,e⟩ := mem_filter.mp hp
      exact ⟨(mem_product.mp i).1,mem_filter.mpr ⟨(mem_product.mp i).2,e.symm⟩⟩)
    (fun _ _ => Code.size le_rfl)
  exact h.mono (by intro t _; linarith)

theorem conditional {l : A → B × B → ℝ}
    (p : 0 < instances S K) (h : ∀ x ∈ S, Code (same (K x) f) (l x)) :
    (resample S K f p).mean
      (fun t => log #(K t.1) + log #(cell (K t.1) f (f t.2.1))) ≤
    (resample S K f p).mean (fun t => l t.1 t.2) := by
  let R := S.filter (fun x => 0 < #(K x))
  have base : Code R (fun x => log (instances S K) - log #(K x)) :=
    Code.ratio p (fun _ a => (mem_filter.mp a).2)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
  have a := Code.sections (R := trials S K f) (K := fun x => same (K x) f) base
    (fun t ht => by
      obtain ⟨i,j,k,e⟩ := triple.mp ht
      exact ⟨mem_filter.mpr ⟨i,card_pos.mpr ⟨_,j⟩⟩,mem_filter.mpr ⟨mem_product.mpr ⟨j,k⟩,e⟩⟩)
    (fun x hx => h x (mem_filter.mp hx).1)
  let u := fun t : A × B × B => log (instances S K) - log #(K t.1)
  let v := fun t : A × B × B => log #(K t.1) + log #(cell (K t.1) f (f t.2.1))
  have b : (resample S K f p).mean (u+v) ≤
      (resample S K f p).mean (u + fun t => l t.1 t.2) := by
    apply Law.lengths _ _ a
    intro t ht
    have := cell_pos (triple.mp ht).2.1 f
    simp only [resample,log_inv,neg_neg,log_mul (by positivity : (instances S K : ℝ) ≠ 0)
      (by positivity : (#(cell (K t.1) f (f t.2.1)) : ℝ) ≠ 0),Pi.add_apply,u,v]
    ring
  rw [map_add,map_add] at b
  exact le_of_add_le_add_left b

end Mettapedia.Combinatorics.WitnessRigidity.Resampling
