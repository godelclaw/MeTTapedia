import Mettapedia.Combinatorics.WitnessRigidity.UniformLevel

/-!
# Paying for a loss of one or two directions

Include the lost directions in a three-dimensional space on
the opposite branch. At high order one may instead charge the
whole support of a single direction or the joint support of two.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x : Finset ι} {i : ι} {b : Bool} {m r : ℕ}
  {U V : Submodule F (Finset ι → F)} {S : Finset (Finset ι)}
variable {n j a : ℕ}

omit [DecidableEq ι] in
theorem extend_dimension (sub : U ≤ V) (lo : finrank F U ≤ a) (hi : a ≤ finrank F V) :
    ∃ W : Submodule F (Finset ι → F), U ≤ W ∧ W ≤ V ∧ finrank F W = a := by
  induction n : a - finrank F U generalizing U with
  | zero => exact ⟨U,le_rfl,sub,by omega⟩
  | succ n ih =>
    have no : ¬V ≤ U := fun p => by have := Submodule.finrank_mono p; omega
    obtain ⟨w,hw,miss⟩ := Set.not_subset.mp no
    let B := U ⊔ Submodule.span F {w}
    have sz : finrank F B = finrank F U + 1 := Submodule.finrank_sup_span_singleton miss
    have le : B ≤ V := sup_le sub (Submodule.span_le.mpr (by simpa using hw))
    obtain ⟨W,u,v,s⟩ := ih le (by omega) (by omega)
    exact ⟨W,le_sup_left.trans u,v,s⟩

theorem Family.early (hs : Family f Y V) (p : Pivot f Y)
    (ord : V ≤ vanishing ι F (Y.card+j-1)) (dim : 3 ≤ finrank F V)
    (sub : U ≤ level V (Y.card+j)) (small : finrank F U ≤ 2) (low : j ≤ 1) :
    ((3+finrank F U)*2^j + 4) * 2^Y.card ≤ 4 * weight f := by
  obtain ⟨W,le,inside,sz⟩ := extend_dimension (sub.trans (level_le ..)) (by omega) dim
  have h : Family f Y W := fun u hu => hs u (inside hu)
  have pay := h.bound p sz.le
  have e : U ≤ level W (Y.card+j) := le_inf le (sub.trans inf_le_right)
  have a := Submodule.finrank_mono e
  apply le_trans _ pay
  apply Nat.mul_le_mul_right
  unfold cost
  interval_cases j
  · rw [Nat.add_zero] at a
    omega
  have good : W ≤ vanishing ι F Y.card := inside.trans (by simpa using ord)
  rw [show level W Y.card = W from inf_eq_left.mpr good]
  omega

theorem Family.one_deep (hs : Family f Y V) (p : Pivot f Y)
    (ord : V ≤ vanishing ι F (Y.card+j)) (live : 0 < finrank F V) (high : 2 ≤ j) :
    2^j * 2^Y.card + 2^Y.card ≤ weight f := by
  have le : level V (Y.card+j) = V := inf_eq_left.mpr ord
  obtain ⟨g,d,_⟩ := hs.exists_direction (m := Y.card+j) (by rwa [le])
  have z : pairing f Y g g = 0 := by
    have v := d.depth.mul_linear d.linear
    exact face_zero (v.mono (by omega)) (v Y (by omega))
  have := fewer p z
  have q := d.minimum
  rw [add_comm,pow_add] at q
  omega

theorem Family.little (hs : Family f Y V) (p : Pivot f Y)
    (ord : V ≤ vanishing ι F (Y.card+j-1)) (dim : 3 ≤ finrank F V)
    (sub : U ≤ level V (Y.card+j)) (pos : 1 ≤ finrank F U) (small : finrank F U ≤ 2) :
    ((3+finrank F U)*2^j + 4) * 2^Y.card ≤ 4 * weight f := by
  by_cases low : j ≤ 1
  · exact hs.early p ord dim sub small low
  have h : Family f Y U := fun u hu => hs u (sub hu).1
  have deep : U ≤ vanishing ι F (Y.card+j) := sub.trans inf_le_right
  by_cases one : finrank F U = 1
  · rw [one]
    linarith [h.one_deep p deep pos (by omega)]
  have t := h.estimate (j := j+1) (by simpa [← Nat.add_assoc] using deep) (by omega)
  have a := Nat.mul_le_mul_right (2^Y.card)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ j by omega))
  have eq : finrank F U = 2 := by omega
  rw [eq,pow_succ _ j] at t
  rw [eq]
  linarith

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
