import Mettapedia.Combinatorics.WitnessRigidity.SkipEdgeExperiment

/-!
# No loss from adaptive exterior conditioning when bounding split edges
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipEdge
open Finset CrossMass CrossRead SkipLaw SkipTrace
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {x y z : Bits I} {i j : I} {U F : Finset I}
variable {b : Block I} {d : B → Block I} {a c : B} {w m : Bits I → ℝ} {P : Bits I → Prop}
variable {H K : Finset (I × I)} {p q : I × I} {O : Bits I → Finset I}
variable [Fintype I]
variable [Fintype B] {h r e : ℕ}

def ratio : ℝ := 1 + 1 / 300

theorem experiment (hg : Correct G d) (hi : Induced G H)
    (hp : Pins G (freeze G H (outside d a c) z) z m)
    (hP : ∀ x, P x → Direct G H d a c h r x) :
    Experiment G H (released G H (outside d a c) z) d a c h r z m (keep m P) where
  group := hi.freePart _ _
  pins := hp
  cell := by
    refine Cell.of_pins hg hp (Subset.refl _) (fun x _ hx => (hP _ hx).pass) ?_
    intro x hx _
    have he := (hp.support hx).2
    have hu := stable_out d a c z x (fun _ hh => he _ (frozen_outer _ _ _ _ hh))
    rw [hu]
    exact frozen_outer _ _ _ _
  prior := keep_le hp.pos _
  selected x hx := hP x (kept hx).2
  same _ hx := (hi.release (stable_out d a c) (hp.support (kept hx).1).2).symm
  law := hi.bonds hp

theorem direct_bulk [Nonempty I] (hg : Correct G d) (hi : Induced G H)
    (hs : ∀ i j, G i j → G j i) (hl : ∀ i, ¬ G i i) (hn : a ≠ c)
    (hP : ∀ x, P x → Direct G H d a c h r x) :
    (bulk (base G) P)^3 * ratio^h ≤ ratio^(2 * r) := by
  have hp := bulk_pos (base_pins hs hl).pos P
  have hr : 0 < ratio := by norm_num [ratio]
  rcases hp.eq_or_lt with he|he
  · rw [← he,zero_pow (by decide : 3 ≠ 0),zero_mul]
    positivity
  obtain ⟨z,m,_,hm,hb⟩ := condition hs hl (hi.stable (stable_out d a c)) he
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hb 3)
    (pow_nonneg hr.le _)) ((experiment hg hi hm hP).savings hn)

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipEdge
