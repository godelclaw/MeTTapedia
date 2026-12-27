import Mettapedia.Combinatorics.WitnessRigidity.ConditionalGridCompare

/-!
# The two exact endpoint obstructions at one half
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ConditionalGrid
open Finset JointTest ThreePoint
open scoped Classical

variable {X : Type*} [Lattice X]
variable {f g : X → ℝ} {x y : X}

noncomputable section

variable {S C : X → Prop} {a b : ℝ}

/-- Two newly conditioned outcomes, exactly one in the event.
A negative sign denotes the reverse change. -/
def Switch (S C : X → Prop) (s : ℝ) :=
  ∃ x y, change (bit C) x y = 2*s ∧ change (bit fun z => S z ∧ C z) x y = s

theorem middle : Interior (1/2) := by norm_num [Interior]

theorem half (ha : Interior a) (h : Test (cost S C a)) : Test (cost S C (1/2)) :=
  shift ha middle (.inr (by norm_num [Toward])) h

theorem lower (h : Test (cost S C a)) (ht : Switch S C 1) : 1 ≤ 2*a := by
  obtain ⟨x,y,hc,he⟩ := ht
  have hh : ¬ C x ∧ ¬ C y := by
    unfold change bit at hc
    split_ifs at hc <;> first | tauto | norm_num at hc
  by_contra! hn
  have hr : Rises (cost S C a) x y := rises_iff.mpr (by rw [hc,he];linarith)
  have hz : cost S C a x + cost S C a y = 0 := by simp [cost,bit,hh.1,hh.2]
  exact hr.not_ge ((h.pair x y hz.le).trans hz.ge)

theorem upper (ha : Interior a) (h : Test (cost S C a)) (ht : Switch S C (-1)) :
    2*a ≤ 1 := by
  obtain ⟨x,y,hc,he⟩ := ht
  have hh : C x ∧ C y ∧ ¬ C (x ⊓ y) ∧ ¬ C (x ⊔ y) := by
    unfold change bit at hc
    split_ifs at hc <;> first | tauto | norm_num at hc
  have hs : (S x ∧ ¬S y) ∨ (S y ∧ ¬S x) := by
    by_cases hx : S x <;> by_cases hy : S y <;>
      first | tauto | norm_num [change,bit,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,hx,hy] at he
  by_contra! hn
  have hr : Rises (cost S C a) x y := rises_iff.mpr (by rw [hc,he];linarith)
  have hp (z) (hz : C z) (he : S z) : 0 < cost S C a z := by
    simpa [cost,bit,hz,he] using ha.2
  have hm (z) (hz : C z) (he : ¬S z) : cost S C a z < 0 := by
    simpa [cost,bit,hz,he] using ha.1
  rcases hs with ⟨hx,hy⟩|⟨hy,hx⟩
  · exact opposed h (hp _ hh.1 hx) (hm _ hh.2.1 hy) hr
  · exact opposed h (hp _ hh.2.1 hy) (hm _ hh.1 hx) hr.symm

end

end Mettapedia.Combinatorics.WitnessRigidity.ConditionalGrid
