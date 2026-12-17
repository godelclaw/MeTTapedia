import Mettapedia.Combinatorics.WitnessRigidity.InteriorOmission

/-!
# Rounding to two minimum faces by the first gap
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


theorem rounds (p : Pivot f Y) (nn : 0 < Y.card) (d : Centered f Y g)
    (live : f*g ≠ 0) (o : Vanishes (f*g) Y.card)
    (dim : 1+Y.card+4 ≤ finrank F (readings f))
    (near : charge Y.card (weight f) < 5) : weight f = 2*2^Y.card := by
  have t : 4*weight f < 9*2^Y.card := by
    rw [← not_le,charge_le] at near
    norm_cast at near
    omega
  obtain ⟨a,miss⟩ := omits nn p.lower d.linear o dim t
  let z (b : F) := fun x => g x - b
  have good (b) : weight (f*z b) = 2^Y.card ∨ 5*2^Y.card ≤ 4*weight (f*z b) := by
    have e : Vanishes (f*z b) Y.card := by
      convert o.sub (p.lower.scale b) using 1
      ext x; simp [z,mul_sub,mul_comm]
    obtain ⟨x,hx,v⟩ := nonconstant p d live b
    exact e.gap.resolve_left ((weight_pos (f := f*z b)).mpr ⟨x,mul_ne_zero hx (sub_ne_zero.mpr v)⟩).ne'
  let b := a+1
  let c := a-1
  have cl (x) : z b x ≠ 0 ∨ z c x ≠ 0 := by
    exact (show ∀ u v : F, u-(v+1) ≠ 0 ∨ u-(v-1) ≠ 0 by decide) (g x) a
  have empty : f*(z b*z c) = 0 := by
    funext x
    by_cases v : f x = 0
    · simp [v]
    rw [Pi.mul_apply,show (z b*z c) x = 0 from
      (show ∀ u v : F, u ≠ v → (u-(v+1))*(u-(v-1)) = 0 by decide) _ _ (miss x v),mul_zero]
    rfl
  have e := overlap_weight f cl
  rw [empty,show weight (0 : Finset ι → F) = 0 by simp [weight]] at e
  have := good b
  have := good c
  omega

theorem wide_split (p : Pivot f (insert i Y)) (hi : i ∉ Y) (nn : 0 < Y.card)
    (low : rank (cut F i b f) Y ≤ 3) (big : 4 ≤ rank f (insert i Y))
    (fullrank : 4 ≤ rank (cut F i (!b) f) Y)
    (near : charge Y.card (weight (cut F i (!b) f)) < 5) :
    ∃ u v, Piece f Y.card u ∧ Piece f Y.card v ∧ side i (!b) = u+v := by
  have y := branch_pivot p hi (!b)
  have dim : 1+Y.card+4 ≤ finrank F (readings (cut F i (!b) f)) := by
    rw [dimension y]
    unfold rank at fullrank
    omega
  have a := child_rank p hi b
  obtain ⟨u,⟨mem,k⟩,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.finrank_eq_zero.mpr
      (show loss (residualSpace f (insert i Y)) i b ≠ 0 by omega))
  obtain ⟨g,d,rfl⟩ := full f _ u mem
  have z := LinearMap.mem_ker.mp k
  have eq := alive z
  rw [cut_mul] at eq z
  have o := (full f _).order p
  rw [card_insert_of_notMem hi,Nat.add_sub_cancel] at o
  have high' : Vanishes (cut F i (!b) f * g) Y.card := by rw [eq]; exact o mem
  have size := rounds y nn (branch_centered d hi _) (eq.trans_ne ne) high' dim near
  exact split_binary y size dim (branch_centered d hi _) (eq.trans_ne ne) high'
    (by rwa [Bool.not_not])

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
