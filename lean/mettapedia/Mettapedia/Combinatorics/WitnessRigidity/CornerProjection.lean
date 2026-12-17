import Mettapedia.Combinatorics.WitnessRigidity.CornerGraph
import Mettapedia.Combinatorics.WitnessRigidity.Endpoint

/-!
# Lossless affine projections preserve stability

The retained signs are read directly. The remaining signs are affine
predictions from the retained coordinates. This works even when the
projected table is extended to the full cube by ignoring unused bits.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Corner

open Spin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Finset ι → Prop}
  {x y a b c u v w z : Finset ι} {L : Finset ι → F} {m d : ℕ}
variable {S Y : Finset ι} {f g : Finset ι → F}

theorem projected_extension (h : AffineProjection f S) :
    ∃ A, Extension (fun y => projected f S y ≠ 0) (fun x => f x ≠ 0)
      (fun x => x ∩ S) A := by
  choose L lin eq using (fun i => h i)
  let A (i : ι) (x : Finset ι) := if i ∈ S then spin i x else 1 + L i (x ∩ S)
  have read (x) (hx : f x ≠ 0) (i) : A i (x ∩ S) = spin i x := by
    by_cases hi : i ∈ S
    · simp [A,spin,hi]
    simp [A,hi,inter_assoc,eq i x hx,spin_bit]
  refine ⟨A,fun i => (LinearForm.bit F i).limit S,?_,read,?_⟩
  · intro i
    by_cases hi : i ∈ S
    · simpa only [A,ite_eq_left hi] using spin_linear i
    simpa only [A,ite_eq_right hi] using (LinearForm.const 1).add ((lin i).limit S)
  intro s
  rw [h.extension]
  constructor
  · rintro ⟨x,hx,e⟩
    refine ⟨x,hx,fun i => ?_⟩
    rw [← read x hx,e]
    by_cases hi : i ∈ S
    · simp [A,spin,hi]
    simp [A,hi,inter_assoc]
  rintro ⟨x,hx,e⟩
  refine ⟨x,hx,spin_ext (fun i => ?_)⟩
  by_cases hi : i ∈ S
  · have g : spin i s = spin i x := by simpa [A,hi] using e i
    simpa [spin,hi] using g.symm
  simp [spin,hi]

theorem of_projection (h : AffineProjection f S)
    (g : Stable fun y => projected f S y ≠ 0) : Stable fun x => f x ≠ 0 := by
  obtain ⟨_,e⟩ := projected_extension h
  exact e.stable g

theorem small_projection (h : Vanishes f m) (pos : 0 < weight f)
    (lt : 2 * weight f < 3 * 2^m) :
    ∃ S, AffineProjection f S ∧ DegreeLE (projected f S) 1 := by
  obtain ⟨Y,p⟩ := exists_pivot (weight_pos.mp pos)
  have size : Y.card = m := by
    have := p.le h
    by_contra hn
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+1 ≤ Y.card by omega)
    rw [pow_succ] at he
    have := p.minimum
    omega
  by_cases hu : ∃ i, 0 < weight (residual f Y i)
  · obtain ⟨i,hi⟩ := hu
    have sp : SmallPivot f Y := ⟨p,by rwa [size]⟩
    have le := card_insert_le i Y
    exact ⟨_,sp.recover hi,((h.projected_cost _).mono (by omega)).degree⟩
  refine ⟨Y,fun j => ⟨_,p.predict_linear j,fun x hx => ?_⟩,
    ((h.projected_cost _).mono (by omega)).degree⟩
  exact (predict_restrict (Subset.refl _) f j x).trans
    (inactive_prediction (fun b => hu ⟨j,b⟩) hx).symm

end Corner

end Mettapedia.Combinatorics.WitnessRigidity
