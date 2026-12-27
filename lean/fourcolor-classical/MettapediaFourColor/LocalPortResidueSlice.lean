import MettapediaFourColor.LocalPortResidueStable

/-!
# Looking from a private witness of an edge

Normalize all other coordinates by their values on the witness.
In the affine slice where the distinguished coordinate is fixed
and nonzero, the other ratios must take all three values.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open SphericalTurns
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I : Type*} {W U : Submodule K (I → K)} {F T : Finset I}
  {i j k : I} {a b : K}

variable {x p : I → K}

def ratio (p x : I → K) (j : I) := x j / p j

def FullRange (T : Finset I) (f : I → K) : Prop := ∀ a, ∃ j ∈ T, f j = a

theorem Block.range (t : Block W T) (u : p ∈ W) (e : p i = 0)
    (v : ∀ j ∈ T, j ≠ i → p j ≠ 0) (w : x ∈ W) (hit : x i ≠ 0)
    [DecidableEq I] : FullRange (T.erase i) (ratio p x) := by
  intro a
  by_contra! h
  apply t.fails
  refine ⟨_,W.sub_mem w (W.smul_mem a u),fun j hj => ?_⟩
  change x j - a * p j ≠ 0
  by_cases n : j = i
  · rw [n,e,mul_zero,sub_zero]
    exact hit
  exact sub_ne_zero.mpr fun k => h j (Finset.mem_erase.mpr ⟨n,hj⟩)
    ((div_eq_iff (v j hj n)).mpr k)

theorem Cap.perturb (s : Cap W T) (hi : i ∈ T)
    (hj : j ∈ T) (hk : k ∈ T) (jk : j ≠ k)
    (u : p j ≠ 0) (v : p k ≠ 0) (w : x ∈ W) (hit : x i ≠ 0) :
    ∃ y ∈ W, y i = 0 ∧ ratio p y j ≠ ratio p y k := by
  by_contra! h
  let c := p j / p k
  let b := (x j - c * x k) / x i
  have eq (z : I → K) (ok : z ∈ W) : z j - c * z k = b * z i := by
    let r := z - (z i / x i) • x
    have r0 : r i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hit).symm
    have g := h r (W.sub_mem ok (W.smul_mem _ w)) r0
    have f : r j = c * r k := by
      unfold ratio at g
      rw [(div_eq_iff u).mp g]
      unfold c
      ring
    simp only [r,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at f
    unfold b
    linear_combination f
  have bn : b ≠ 0 := by
    obtain ⟨z,a,m,n⟩ := s.1 k hk j hj jk.symm
    intro b0
    have g := eq z a
    rw [b0,m,mul_zero,sub_zero,zero_mul] at g
    exact n g
  have rel : Triple W T j k i (-c) (-b) := by
    refine ⟨hj,hk,hi,neg_ne_zero.mpr (div_ne_zero u v),neg_ne_zero.mpr bn,?_⟩
    intro z a
    linear_combination eq z a
  exact jk (s.2 rel)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
