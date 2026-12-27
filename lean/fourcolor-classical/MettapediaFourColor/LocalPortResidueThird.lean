import MettapediaFourColor.LocalPortResidueSeven

/-!
# Separating a third ratio

At a triple collision, one can vary the third ratio while keeping
the first two equal and the distinguished coordinate fixed.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open SphericalTurns
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I : Type*} {W U : Submodule K (I → K)} {F T : Finset I}
  {i j k : I} {a b : K}

variable {l : I} {x p : I → K}

theorem Block.third_direction (t : Block W T) (s : Cap W T)
    (hj : j ∈ T) (hk : k ∈ T) (hl : l ∈ T) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    ∃ z ∈ W, z j = 0 ∧ z k = 0 ∧ z l ≠ 0 := by
  obtain ⟨v,q,e,h⟩ := t.alone hj
  obtain ⟨w,r,_,m⟩ := s.1 k hk j hj jk.symm
  have nk := h k hk jk.symm
  have nl := h l hl jl.symm
  obtain ⟨y,u,a,b⟩ := s.perturb hj hk hl kl nk nl r m
  refine ⟨_,W.sub_mem u (W.smul_mem (y k / v k) q),?_,?_,?_⟩
  · simp [a,e]
  · exact sub_eq_zero.mpr (div_mul_cancel₀ _ nk).symm
  · intro f
    exact b ((eq_div_iff nl).mpr (sub_eq_zero.mp f).symm)

theorem ratio_shift (p z x : I → K) (c : K) (j : I) :
    ratio p (z - c • x) j = ratio p z j - c * ratio p x j := by
  simp only [ratio,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_div,mul_div_assoc]

theorem Block.third_shift (t : Block W T) (s : Cap W T)
    (hj : j ∈ T) (hk : k ∈ T) (hl : l ∈ T) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (u : x ∈ W) (m : x i ≠ 0) (v : p l ≠ 0)
    (c : ratio p x j = ratio p x k) (d : ratio p x j = ratio p x l) :
    ∃ y ∈ W, y i = 0 ∧ ratio p y j = ratio p y k ∧ ratio p y j ≠ ratio p y l := by
  obtain ⟨z,a,b,e,f⟩ := t.third_direction s hj hk hl jk jl kl
  refine ⟨_,W.sub_mem a (W.smul_mem (z i / x i) u),?_,?_,?_⟩
  · exact sub_eq_zero.mpr (div_mul_cancel₀ _ m).symm
  · rw [ratio_shift,ratio_shift,c]
    simp [ratio,b,e]
  · rw [ratio_shift,ratio_shift,d]
    exact fun h => div_ne_zero f v
      ((sub_left_inj.mp h).symm.trans (by simp [ratio,b]))

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
