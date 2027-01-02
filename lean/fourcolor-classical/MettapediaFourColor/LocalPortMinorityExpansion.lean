import MettapediaFourColor.LocalPortMinorityModels

/-!
# A ten-parameter description of every stalled measure

A cut contributes its ordinary count if the two parts both read
as saturated pentagons. When the two first colours agree there is
also a correction. That correction can be negative.
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Fifths
open Board

def primary (N : Rim → ℤ) (k : Id) := N (seed false k)
def joint (N : Rim → ℤ) (k : Id) := N (seed true k)
def correction (N : Rim → ℤ) (k : Id) :=
  joint N k - primary N k - primary N (k+1)

def join (f g : Id → ℤ) (w : Rim) :=
  ∑ k, (f k * model false k w + g k * model true k w)

theorem read_first (f g : Id → ℤ) (j : Id) :
    join f g (seed false j) = f j := by
  unfold join
  simp only [fun k => (sample_read k j).1,fun k => (sample_read k j).2.1]
  simp [mul_ite]

theorem read_joint (f g : Id → ℤ) (j : Id) :
    join f g (seed true j) = f j + f (j+1) + g j := by
  have two (k : Id) :
      model false k (seed true j) =
        (if k = j then 1 else 0) + (if k = j+1 then 1 else 0) := by
    rw [(sample_read k j).2.2.1]
    have ne : j ≠ j+1 := (show ∀ x : Id, x ≠ x+1 by decide +kernel) _
    by_cases eq : k = j
    · simp [eq,ne]
    simp [eq]
  unfold join
  simp only [two,fun k => (sample_read k j).2.2.2,mul_add,Finset.sum_add_distrib]
  simp [mul_ite]

theorem join_live (f g : Id → ℤ) : Restricted (join f g) := by
  intro w ne
  by_contra no
  have vanish (t k) : model t k w = 0 := by
    by_contra v
    exact no (model_live t k w v)
  exact ne (by simp [join,vanish])

theorem join_name (f g : Id → ℤ) : Anonymous (join f g) := by
  intro e w
  simp only [join,fun t k => model_name t k e w]

theorem join_alt (f g : Id → ℤ) : Alternates (join f g) := by
  intro a nz w i
  unfold join
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  simp only [mul_add,mul_left_comm (rise a w _) (f k),mul_left_comm (rise a w _) (g k),
    Finset.sum_add_distrib,← Finset.mul_sum,alternating_model _ _ a nz w i,mul_zero,add_zero]

theorem expansion {N : Rim → ℤ} (name : Anonymous N) (alt : Alternates N)
    (live : Restricted N) :
    N = join (primary N) (correction N) := by
  apply rigid name (join_name _ _) alt (join_alt _ _) live (join_live _ _)
  intro t k
  cases t
  · rw [read_first]; rfl
  rw [read_joint,correction,joint]
  omega

theorem unique {N : Rim → ℤ} {f g : Id → ℤ} (h : N = join f g) :
    f = primary N ∧ g = correction N := by
  subst N
  constructor
  · funext i
    exact (read_first _ _ _).symm
  funext k
  rw [correction,joint,primary,primary,read_first,read_first,read_joint]
  omega

def Stalled (b : Measure 10) := ∀ w, 0 < b.mass w → Many w
def weight (b : Measure 10) (w : Rim) : ℤ := b.mass w

theorem stalled (b : Measure 10) (h : Stalled b) :
    weight b = join (primary (weight b)) (correction (weight b)) := by
  apply expansion (anonymous_mass b) (alternating b)
  intro w ne
  have v : 0 < b.mass w := by dsimp only at ne; omega
  exact ⟨b.proper v,h w v⟩

end Fifths

end
end FourColor.Augment.Local.Port.Dual.Minority
