import Mettapedia.Combinatorics.WitnessRigidity.MomentRadical

/-!
# Recognizing every affine equation on a ternary support

First moments of the weighted reading suffice in cells of size at most
four. Only the two highest coefficient layers with at most two
outside coordinates need be known.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}

theorem affine_zero (p : Pivot f Y) (w : weight f < 2^(Y.card+1))
    (small : ∀ y ⊆ Y, (cell f Y y).card ≤ 4) (lin : LinearForm h) :
    Window Y 1 (Y.card+1) (f*h) 0 ↔ ∀ x, f x ≠ 0 → h x = 0 := by
  constructor
  · intro test x hx
    have e := detect p w test small (fun _ _ _ =>
      ⟨h,lin.cost.degree,fun z _ nz => (show ∀ t : F, t ≠ 0 → t*t = 1 by decide) _ nz⟩)
    exact (mul_eq_zero.mp (congrFun e x)).resolve_left hx
  intro zero
  have e : f*h = 0 := by
    funext x
    by_cases nz : f x = 0
    · simp [nz]
    simp [zero x nz]
  rw [e]
  exact fun _ _ _ => rfl

theorem four_affine (p : Pivot f Y) (w : 4 * weight f < 7 * 2^Y.card)
    (lin : LinearForm h) :
    Window Y 1 (Y.card+1) (f*h) 0 ↔ ∀ x, f x ≠ 0 → h x = 0 :=
  affine_zero p (by rw [pow_succ]; omega) (fun y _ => p.cell_below_seven_quarters w y) lin

theorem Window.equations (e : Window Y 2 (Y.card+2) f g)
    (p : Pivot f Y) (w : 4 * weight f < 7 * 2^Y.card)
    (lin : LinearForm h) (zero : ∀ x, g x ≠ 0 → h x = 0) : ∀ x, f x ≠ 0 → h x = 0 := by
  have z : g*h = 0 := by
    funext x
    by_cases nz : g x = 0
    · simp [nz]
    simp [zero x nz]
  apply (four_affine p w lin).mp
  rw [← z]
  exact e.multiply lin.cost.degree

theorem Window.carries (e : Window Y 2 (Y.card+2) f g)
    (p : Pivot f Y) (w : 4 * weight f < 7 * 2^Y.card)
    (a : AffineProjection g S) :
    ∃ L : ι → Finset ι → F, ∀ i, LinearForm (L i) ∧ (∀ x, f x ≠ 0 → L i (x ∩ S) = bit F i x) ∧
      ∀ x, g x ≠ 0 → L i (x ∩ S) = bit F i x := by
  choose L lin read using a
  refine ⟨L,fun i => ⟨lin i,?_,read i⟩⟩
  have h := ((lin i).limit S).sub (LinearForm.bit F i)
  exact fun x hx => sub_eq_zero.mp
    (e.equations p w h (fun y hy => sub_eq_zero.mpr (read i y hy)) x hx)

theorem Window.equal (e : Window Y 2 (Y.card+2) f g)
    (p : Pivot f Y) (w : 4 * weight f < 7 * 2^Y.card)
    (r : Pivot g Y) (t : 4 * weight g < 7 * 2^Y.card) : f = g := by
  obtain ⟨S,sub,sz,a⟩ := r.seven_quarters t
  obtain ⟨L,reads⟩ := e.carries p w a
  have b : AffineProjection (f-g) S := by
    refine fun i => ⟨L i,(reads i).1,?_⟩
    intro x hx
    by_cases nz : f x = 0
    · exact (reads i).2.2 x (fun u => hx (by simp [nz,u]))
    exact (reads i).2.1 x nz
  have z := e.diff (S := S) (by rw [card_sdiff_of_subset sub]; omega)
  have low : weight (f-g) < 2^(Y.card+2) := by
    have := diff_le f g
    rw [pow_add]
    omega
  exact sub_eq_zero.mp (zero_small (b.order_iff.mpr z) low)

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
