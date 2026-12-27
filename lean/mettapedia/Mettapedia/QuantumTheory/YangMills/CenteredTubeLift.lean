import Mettapedia.QuantumTheory.YangMills.CenteredTube

/-!
# Reflection of every centered cell in a tube

Reflect both the order of cells and the offsets inside them. A step
crossing a seam of a small cell can still be interior to the tube.
Only the seams that persist all the way to the terminal lattice
change sheets.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge.Tube

open CenteredConnectors CenteredWords CenteredTileBound

variable {d i j : Axis} {n m : Axis → ℕ} {L : Type} {S : Seams n} {k : ℕ}

def offset (q : Sheet d) (z : Site) : Site := fun i => if q.val i then -z i else z i

theorem offset_tile (q : Sheet d) {z : Site} (hz : z ∈ tile k) : offset q z ∈ tile k := by
  refine mem_tile.mpr fun i => ?_
  have := mem_tile.mp hz i
  rw [offset]
  split <;> omega

theorem twice (q : Sheet d) (z : Site) : offset q (offset q z) = z := by
  funext i
  cases h : q.val i <;> simp [offset,h]

theorem swap (q : Sheet d) (hi : i ≠ d) (z : Site) (hz : z i = k) :
    offset q (seam k z i) = offset (flip q i) z := by
  funext j
  by_cases hj : j = i
  · subst j
    cases h : q.val i <;> simp [offset,flip_at q hi,seam,h,hz]
  · simp [offset,seam,hj,flip_other q hj]

theorem move_inside (q : Sheet d) (v : L × Box m) (z : Site) (i : Axis) :
    move (v.1,point k m v.2 (offset q z)) i (q.val i) =
    (v.1,point k m v.2 (offset q (z + basis i))) := by
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases hj : j = i
  · subst j
    cases hh : q.val i <;> simp [move,point,offset,hop,unit,basis,hh] <;> ring
  · cases hh : q.val i <;> simp [move,point,offset,hop,unit,basis,hj]

def put (k : ℕ) (v : L × Box m) (z : Site) : L × Box (dilate k m) :=
  (v.1,point k m v.2 z)

theorem move_wrap (q : Sheet d) (v : L × Box m) {z : Site} (hz : z i = k) :
    move (put k v (offset q z)) i (q.val i) =
    put k (move v i (q.val i)) (offset q (seam k z i)) := by
  have he : anchor k m (v.2 + unit m i) =
      anchor k m v.2 + (2*k+1) • unit (dilate k m) i := (rectangle k m).step v.2 i
  cases hh : q.val i
  · refine Prod.ext rfl ?_
    change point k m v.2 (offset q z) + unit (dilate k m) i =
      point k m (v.2 + unit m i) (offset q (seam k z i))
    unfold point
    rw [he]
    funext j
    by_cases hj : j = i
    · subst j
      simp [offset,unit,seam,hh,hz]
      ring
    · simp [offset,unit,seam,hj]
  · have hn : anchor k m (v.2 + -unit m i) =
        anchor k m v.2 - (2*k+1) • unit (dilate k m) i := by
      have hu : anchor k m (v.2 + -unit m i + unit m i) =
          anchor k m (v.2 + -unit m i) + (2*k+1) • unit (dilate k m) i :=
        (rectangle k m).step (v.2 + -unit m i) i
      rw [neg_add_cancel_right] at hu
      exact eq_sub_of_add_eq hu.symm
    refine Prod.ext rfl ?_
    change point k m v.2 (offset q z) + -unit (dilate k m) i =
      point k m (v.2 + -unit m i) (offset q (seam k z i))
    unfold point
    rw [hn]
    funext j
    by_cases hj : j = i
    · subst j
      simp [offset,unit,seam,hh,hz]
      ring
    · simp [offset,unit,seam,hj]
namespace Atlas

variable (C : Atlas d S L m) [∀ i, NeZero (n i)] [∀ i, NeZero (m i)]

def relabel (k : ℕ) (d : Axis) (n : Axis → ℕ) :
    (Sheet d × Box n) × ↥(tile k) ≃ (Sheet d × Box n) × ↥(tile k) where
  toFun w := (w.1, ⟨offset w.1.1 w.2.val, offset_tile _ w.2.property⟩)
  invFun w := (w.1, ⟨offset w.1.1 w.2.val, offset_tile _ w.2.property⟩)
  left_inv w := Prod.ext rfl (Subtype.ext (twice w.1.1 w.2.val))
  right_inv w := Prod.ext rfl (Subtype.ext (twice w.1.1 w.2.val))

/-- The order of the offsets follows the orientation of the sheet. -/
def refineChart (k : ℕ) :
    Sheet d × Box (dilate k n) ≃ L × Box (dilate k m) :=
  (Equiv.prodCongr (Equiv.refl _) (splitCell k n)).trans <|
    (Equiv.prodAssoc _ _ _).symm.trans <| (relabel k d n).trans <|
    (Equiv.prodCongr C.chart (Equiv.refl _)).trans <| (Equiv.prodAssoc _ _ _).trans <|
    Equiv.prodCongr (Equiv.refl _) (splitCell k m).symm

theorem point_chart (q : Sheet d) (x : Box n) {z : Site} (hz : z ∈ tile k) :
    C.refineChart k (q,point k n x z) =
      put k (C.chart (q,x)) (offset q z) := by
  simp only [refineChart,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_apply,split_point x hz]
  rfl

theorem forward_point (q : Sheet d) (x : Box n) {z : Site} (hz : z ∈ tile k) (i : Axis) :
    let y := point k n x z
    move (C.refineChart k (q,y)) i (q.val i) =
      if Seams.refineGrid k S y i then C.refineChart k (flip q i,y)
      else C.refineChart k (q,y + unit (dilate k n) i) := by
  dsimp only
  rw [C.point_chart q x hz,Seams.point_iff S x hz]
  by_cases ht : z i = k
  · rw [move_wrap q _ ht, C.forward]
    by_cases hw : S x i
    · have h : i ≠ d := by rintro rfl; exact C.open_axis x hw
      rw [ite_eq_left hw,ite_eq_left ⟨ht,hw⟩,C.point_chart _ x hz,swap q h z ht]
    · rw [ite_eq_right hw,ite_eq_right (fun h => hw h.2),next_cell x z i ht,
        C.point_chart q _ (seam_mem hz i)]
  · have hl : z i < k := by have := mem_tile.mp hz i; omega
    rw [ite_eq_right (fun h => ht h.1),← point_step,C.point_chart q x (in_tile hz hl)]
    exact move_inside q _ z i

theorem backward_point (q : Sheet d) (x : Box n) {z : Site} (hz : z ∈ tile k) (i : Axis) :
    let y := point k n x z
    move (C.refineChart k (q,y + unit (dilate k n) i)) i (!(q.val i)) =
      if Seams.refineGrid k S y i then C.refineChart k (flip q i,y + unit (dilate k n) i)
      else C.refineChart k (q,y) := by
  dsimp only
  by_cases h : Seams.refineGrid k S (point k n x z) i
  · obtain ⟨ht,hw⟩ := (Seams.point_iff S x hz i).mp h
    have hn : i ≠ d := by rintro rfl; exact C.open_axis x hw
    rw [ite_eq_left h,next_cell x z i ht,C.point_chart _ _ (seam_mem hz i),
      C.point_chart _ _ (seam_mem hz i)]
    have he := move_wrap q (move (C.chart (q,x + unit n i)) i (!(q.val i))) ht
    rw [show ∀ v : L × Box m, move (move v i (!(q.val i))) i (q.val i) = v by
      intro v; simpa using cancel_move v i (!(q.val i))] at he
    have hs : flip (flip q i) i = q := by
      apply Subtype.ext
      funext j
      by_cases hj : j = i
      · subst j
        simp [flip_at _ hn]
      · simp [flip_other _ hj]
    rw [← he,cancel_move,C.backward,ite_eq_left hw,swap _ hn z ht,hs]
  · have he := C.forward_point q x hz i
    dsimp only at he
    rw [ite_eq_right h] at he
    rw [ite_eq_right h,← he,cancel_move]
def lift (k : ℕ) : Atlas d (Seams.refineGrid k S) L (dilate k m) where
  chart := C.refineChart k
  forward q y i := by
    obtain ⟨⟨x,⟨z,hz⟩⟩,rfl⟩ := (point_bij (n := n) k).surjective y
    exact C.forward_point q x hz i
  backward q y i := by
    obtain ⟨⟨x,⟨z,hz⟩⟩,rfl⟩ := (point_bij (n := n) k).surjective y
    exact C.backward_point q x hz i
  open_axis y hy := C.open_axis _ hy.2
  flat := C.flat.refineGrid k

end Atlas
end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge.Tube
