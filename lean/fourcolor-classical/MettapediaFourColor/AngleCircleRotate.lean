import MettapediaFourColor.AngleCircleList

/-!
# Every admissible ring occurs among the rotations
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

variable {D : Book} {x : Halo}
  (ok : certified rootMoves D 9 starts)

theorem reduce_offset (h : Good x) (t : ℤ) :
    offset x (t % (x.1.1:ℤ)) = offset x t := by
  let d := x.1.1
  have wrap {A : Type} {p : ℤ → A} (q : Function.Periodic p (d:ℤ)) (u : ℤ) :
      p (u + t % (d:ℤ)) = p (u + t) := by
    have v := q.zsmul (t / d) (u + t % (d:ℤ))
    rw [zsmul_eq_mul,Int.cast_id,mul_comm (t / (d:ℤ)),add_assoc,
      Int.emod_add_mul_ediv] at v
    exact v.symm
  simp only [offset,advance]
  exact Prod.ext (Prod.ext rfl (funext (wrap (regular (centre h).here).period)))
    (funext (wrap (p := x.2) h.2))

include ok in
theorem Good.listed (h : Good x) : mark x ∈ allLabels D := by
  classical
  have ex : ∃ t, ∃ i : ℤ, number (encode ((turnWord ^ i) x.1)) = t :=
    ⟨_,0,rfl⟩
  obtain ⟨j,hj⟩ := Nat.find_spec ex
  let y := offset x j
  have r : Good y := h.move j
  have wy := centre r
  have least (i : ℤ) : number (encode y.1) ≤ number (encode ((turnWord ^ i) y.1)) := by
    dsimp only [y,offset]
    rw [hj,← Equiv.Perm.mul_apply,← zpow_add]
    exact Nat.find_min' ex ⟨_,rfl⟩
  obtain ⟨n,hn,d,p⟩ := mem_basis wy.here (lower _ wy least _)
  rw [roots_eq n hn] at p
  refine List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨_,p,?_⟩
  rw [group,← d,number_code (regular wy.here)]
  refine List.mem_flatMap.mpr ⟨_,origin ok r,?_⟩
  have pos : 0 < (y.1.1 : ℤ) := by omega
  have := Int.emod_lt_of_pos (-j) pos
  have b := Int.emod_nonneg (-j) (ne_of_gt pos)
  have c := mem_rotateLabels r (i := (-j % (y.1.1:ℤ)).toNat) (n := y.1.1) (by omega)
  rw [Int.toNat_of_nonneg b,reduce_offset r] at c
  have e : offset y (-j) = x := by
    rw [show y = offset x j by rfl,offset_apply,neg_add_cancel,offset_id]
  rw [e] at c
  exact c

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
