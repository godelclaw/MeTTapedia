import Mettapedia.Combinatorics.WitnessRigidity.MassFour

/-!
# A scalar reading with level sizes five, two and two
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset
open scoped Classical
open Jet

variable {Y : Type*}

theorem in_cell {I : Type*} [Fintype I] {g : I → Y} {z : Y} {x : I} :
    x ∈ cell g z ↔ g x = z :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem split_level (g : Point 2 → Y) (p : Y → F) (z : F)
    (level : ∀ a, #(cell (p ∘ g) a) = if a = z then 5 else 2)
    (u v : Point 2) (i : p (g u) = z) (j : p (g v) = z) (l : g u ≠ g v) :
    Plan g 4 := by
  let _ : DecidableEq (F × Y) := Classical.typeDecidableEq _
  let f (x : Point 2) := (p (g x),if p (g x) = z then g x else g u)
  have b : f u ≠ f v := by
    intro t; apply l; simpa [f,i,j] using congrArg Prod.snd t
  have m : 4 ≤ #(univ.image f) := by
    apply Plane.four (p := Prod.fst) _ (mem_image_of_mem f (mem_univ u))
      (mem_image_of_mem f (mem_univ v)) b (i.trans j.symm)
    intro a
    have r : 0 < #(cell (p ∘ g) a) := by rw [level]; split <;> decide
    obtain ⟨x,t⟩ := card_pos.mp r
    exact ⟨f x,mem_image_of_mem _ (mem_univ x),(in_cell (g := p ∘ g)).mp t⟩
  let S := univ \ cell (p ∘ g) z
  have count : #S = 4 := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),count_plane,level]
    simp
  have outside {x : Point 2} (h : x ∈ S) : #(cell f (f x)) = 2 := by
    have d : p (g x) ≠ z := mt (in_cell (g := p ∘ g)).mpr (mem_sdiff.mp h).2
    have c : cell f (f x) = cell (p ∘ g) (p (g x)) := by
      ext t
      simp only [cell,mem_filter,mem_univ,true_and, Function.comp_apply]
      refine ⟨fun q => congrArg Prod.fst q,fun r => ?_⟩
      simp [f,r,d]
    rw [c,level,ite_eq_right d]
  have size (y : F × Y) : #(cell f y) ≤ 4 := by
    have t : cell f y ⊆ cell (p ∘ g) y.1 := by
      intro x a
      exact (in_cell (g := p ∘ g)).mpr (congrArg Prod.fst ((in_cell (g := f)).mp a))
    by_cases q : y.1 = z
    · have r : cell f y ≠ cell (p ∘ g) y.1 := by
        intro a
        have same (x : Point 2) (s : p (g x) = z) : f x = y := by
          have mem : x ∈ cell (p ∘ g) y.1 := (in_cell (g := p ∘ g)).mpr (s.trans q.symm)
          rw [← a] at mem
          exact (in_cell (g := f)).mp mem
        exact b ((same u i).trans (same v j).symm)
      have k := card_lt_card (lt_of_le_of_ne t r)
      rw [level,ite_eq_left q] at k
      exact Nat.le_of_lt_succ k
    exact (card_le_card t).trans (by rw [level,ite_eq_right q]; decide)
  refine Plan.refine (f := f) (Plan.shares (wide_group S count ?_ (share_max f) ?_ ?_))
    (fun t w a => by simp [f,a])
  · intro x; have a := share_min f size x; norm_num at a; linarith
  · intro x h; rw [share,outside h]; norm_num
  rw [mass]
  exact_mod_cast m

end Mettapedia.Combinatorics.WitnessRigidity.Mass
