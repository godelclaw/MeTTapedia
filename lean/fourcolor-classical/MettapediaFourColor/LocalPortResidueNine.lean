import MettapediaFourColor.LocalPortResidueProduct

/-!
# Eight movable demands after tightening

A smallest blocking set with no permanently zero demand must have
at least nine members. The argument counts translations in a single
affine slice and is independent of the dimension of the ambient space.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open SphericalTurns
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I X : Type*} {B : Finset X} {S : Finset I} {f : X → I → K}
  {j k : I}

theorem incompatible (some : B.Nonempty) (small : S.card = 6 ∨ S.card = 7)
    (range : ∀ z ∈ B, FullRange S (f z)) (r : Rare B f S)
    (pairs : ∀ j ∈ S, ∀ k ∈ S, j ≠ k →
      3 * (∑ z ∈ B, tie (f z j) (f z k)) = B.card) : False := by
  have lower := Finset.sum_lt_sum_of_nonempty some (fun z hz => more (range z hz) small)
  have upper := third_total r
  rw [← Finset.mul_sum, average _ _ _ pairs, Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul] at lower
  have mean := average B S f pairs
  rw [← Finset.mul_sum] at mean
  have factor := congrArg (fun x => (2 * (S.card+4)) * x) mean
  linarith only [lower,upper,factor]

variable {W : Submodule K (I → K)} {T : Finset I}

theorem Block.nine [Finite I] (t : Block W T) (s : Cap W T) (l : Live W T) :
    9 ≤ T.card := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨i,hi⟩ := t.here
  obtain ⟨p,hp,e,v⟩ := t.alone hi
  obtain ⟨x,hx,m⟩ := l i hi
  let C := slice W i (x i)
  let H := T.erase i
  have some : C.Nonempty := ⟨x,mem_slice.mpr ⟨hx,rfl⟩⟩
  have inside {j} (h : j ∈ H) : j ∈ T := (Finset.mem_erase.mp h).2
  have off {j} (h : j ∈ H) : p j ≠ 0 := v j (inside h) (Finset.mem_erase.mp h).1
  by_contra! h
  have hiLo := t.seven s l
  have cases : H.card = 6 ∨ H.card = 7 := by
    unfold H
    rw [Finset.card_erase_of_mem hi]
    omega
  apply incompatible (f := ratio p) some cases
  · intro y hy
    obtain ⟨hy,hit⟩ := mem_slice.mp hy
    exact t.range hp e v hy (hit.trans_ne m)
  · intro j hj k hk b hb jb kb
    exact t.count_third s hi (inside hj) (inside hk) (inside hb) jb kb m (off hb) (off hj)
  intro j hj k hk ne
  obtain ⟨u,q,z,d⟩ := s.perturb hi (inside hj) (inside hk) ne (off hj) (off hk) hx m
  exact ratio_count q z d _

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
