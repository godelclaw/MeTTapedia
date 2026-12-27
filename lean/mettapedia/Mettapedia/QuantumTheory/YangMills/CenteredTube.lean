import Mettapedia.QuantumTheory.YangMills.CenteredCellEnergy

/-!
# Periodic tubes inside a centered blocking

Keep all links in one direction. In the three transverse directions,
cut at the boundaries of the descendants of each terminal site. Each
resulting tube has a periodic double in each transverse direction.
The coordinates below work with actual links even when the period
in the distinguished direction is one.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge

open CenteredConnectors CenteredWords CenteredTileBound

abbrev Seams (n : Axis → ℕ) := Box n → Axis → Prop

namespace Seams

variable {n : Axis → ℕ}

def Flat (S : Seams n) : Prop :=
  ∀ x i j, i ≠ j → (S (x + unit n j) i ↔ S x i)

def full (n : Axis → ℕ) : Seams n := fun _ _ => True

def tested (S : Seams n) : Mask n := fun x i j => ¬(S x i ∧ S x j)

def cut (S : Seams n) (d : Axis) : Seams n := fun x i => i ≠ d ∧ S x i

def inside (S : Seams n) : Mask n := fun x i j => ¬S x i ∧ ¬S x j

def refineGrid (k : ℕ) [∀ i, NeZero (n i)] (S : Seams n) : Seams (dilate k n) :=
  fun y i => let p := splitCell k n y
             p.2.val i = k ∧ S p.1 i

variable [∀ i, NeZero (n i)] {k : ℕ}

theorem point_iff (S : Seams n) (x : Box n) {z : Site} (hz : z ∈ tile k) (i : Axis) :
    refineGrid k S (point k n x z) i ↔ z i = k ∧ S x i := by
  simp only [refineGrid,split_point x hz]

theorem tested_refine (S : Seams n) (k : ℕ) :
    tested (refineGrid k S) = liftMask k (tested S) := by
  funext y i j
  simp only [tested,refineGrid,liftMask]
  apply propext
  tauto

theorem cut_refine (S : Seams n) (k : ℕ) (d : Axis) :
    cut (refineGrid k S) d = refineGrid k (cut S d) := by
  funext y i
  simp only [cut,refineGrid]
  apply propext
  tauto

theorem Flat.refineGrid {S : Seams n} (hs : Flat S) (k : ℕ) :
    Flat (Seams.refineGrid k S) := by
  intro y i j hij
  obtain ⟨⟨x,⟨z,hz⟩⟩,rfl⟩ := (point_bij (n := n) k).surjective y
  by_cases ht : z j = k
  · rw [next_cell x z j ht,point_iff S _ (seam_mem hz j),point_iff S _ hz]
    simp [seam,hij,hs x i j hij]
  · have hl : z j < k := by have := mem_tile.mp hz j; omega
    rw [← point_step,point_iff S _ (in_tile hz hl),point_iff S _ hz,shift,ite_eq_right hij,add_zero]

end Seams

namespace Tube

variable {d i j : Axis} {n m : Axis → ℕ}

/-- The eight orientation choices of the transverse copies. -/
abbrev Sheet (d : Axis) := {q : Axis → Bool // q d = false}

def straight (d : Axis) : Sheet d := ⟨fun _ => false,rfl⟩

def flip (q : Sheet d) (i : Axis) : Sheet d :=
  ⟨fun j => if j = i ∧ i ≠ d then !(q.val j) else q.val j, by simp [q.property]; exact Eq.symm⟩

theorem flip_at (q : Sheet d) (hi : i ≠ d) : (flip q i).val i = !(q.val i) := by
  simp [flip,hi]

theorem flip_other (q : Sheet d) (h : i ≠ j) : (flip q j).val i = q.val i := by
  simp [flip,h]

theorem count (d : Axis) : Fintype.card (Sheet d) = 8 := by
  fin_cases d <;> decide

def hop (m : Axis → ℕ) (i : Axis) (b : Bool) : Box m :=
  if b then -unit m i else unit m i

theorem hop_not (m : Axis → ℕ) (i : Axis) (b : Bool) :
    hop m i (!b) = -hop m i b := by cases b <;> simp [hop]

variable {L : Type}

def move (v : L × Box m) (i : Axis) (b : Bool) := (v.1, v.2 + hop m i b)

/-- A disjoint union of periodic tori. At a cut, advancing in either
direction switches sheet and repeats the boundary site. -/
structure Atlas (d : Axis) (S : Seams n) (L : Type) (m : Axis → ℕ) where
  chart : Sheet d × Box n ≃ L × Box m
  forward : ∀ q x i, move (chart (q,x)) i (q.val i) =
    if S x i then chart (flip q i,x) else chart (q,x + unit n i)
  backward : ∀ q x i, move (chart (q,x + unit n i)) i (!(q.val i)) =
    if S x i then chart (flip q i,x + unit n i) else chart (q,x)
  open_axis : ∀ x, ¬S x d
  flat : Seams.Flat S

abbrev Line (n : Axis → ℕ) (d : Axis) := {x : Box n // x d = 0}

def shape (n : Axis → ℕ) (d : Axis) (i : Axis) := if i = d then n i else 2

instance [∀ j, NeZero (n j)] (i : Axis) : NeZero (shape n d i) := by
  unfold shape
  split <;> infer_instance

def line (d : Axis) (x : Box n) : Line n d :=
  ⟨Function.update x d 0, Function.update_self _ _ _⟩

def vertex (q : Sheet d) (x : Box n) : Box (shape n d) :=
  fun i => if i = d then (x i).cast else if q.val i then 1 else 0

def base (n : Axis → ℕ) (d : Axis) (w : Sheet d × Box n) : Line n d × Box (shape n d) :=
  (line d w.2,vertex w.1 w.2)

theorem base_inj (n : Axis → ℕ) (d : Axis) : Function.Injective (base n d) := by
  rintro ⟨p,x⟩ ⟨q,y⟩ he
  have hl := congrArg (fun v => v.1.val) he
  have hv := congrArg Prod.snd he
  change vertex p x = vertex q y at hv
  change Function.update x d 0 = Function.update y d 0 at hl
  refine Prod.ext (Subtype.ext (funext fun i => ?_)) (funext fun i => ?_)
  · by_cases hi : i = d
    · subst i
      exact p.property.trans q.property.symm
    · have h := congrFun hv i
      have sep (a : ℕ) (ha : a = 2) (u v : Bool) :
          (if u then (1:ZMod a) else 0) = (if v then 1 else 0) → u = v := by
        subst a
        revert u v
        decide
      apply sep (shape n d i) (by simp [shape,hi])
      simpa only [vertex,ite_eq_right hi] using h
  · by_cases hi : i = d
    · subst i
      have sep (a b : ℕ) (ha : b = a) (u v : ZMod a) :
          (u.cast : ZMod b) = v.cast → u = v := by
        subst b
        simp [ZMod.cast_id]
      apply sep _ (shape n d d) (by simp [shape])
      simpa only [vertex,ite_true] using congrFun hv d
    · simpa [hi] using congrFun hl i

theorem base_surj (n : Axis → ℕ) (d : Axis) : Function.Surjective (base n d) := by
  rintro ⟨z,v⟩
  let q : Sheet d := ⟨fun i => decide (i ≠ d ∧ v i ≠ 0),by simp⟩
  let x : Box n := Function.update z.val d (v d).cast
  refine ⟨(q,x),Prod.ext (Subtype.ext ?_) ?_⟩
  · change Function.update x d 0 = z.val
    simp [x,z.property]
  · change vertex q x = v
    funext i
    by_cases hi : i = d
    · subst i
      have cast2 (a b : ℕ) (h : a = b) (y : ZMod a) :
          ((y.cast : ZMod b).cast : ZMod a) = y := by
        subst a
        simp [ZMod.cast_id]
      exact (ite_eq_left rfl).trans (by
        dsimp only [x]
        rw [Function.update_self]
        exact cast2 _ _ (by simp [shape]) _)
    · have h2 (a : ℕ) (h : a = 2) (y : ZMod a) :
          (if y ≠ 0 then 1 else 0) = y := by
        subst a
        revert y
        decide
      simpa [vertex,q,hi] using h2 (shape n d i) (by simp [shape,hi]) (v i)

theorem base_across (q : Sheet d) (x : Box n) (hi : i ≠ d) (b : Bool) :
    move (base n d (q,x)) i b = base n d (flip q i,x) := by
  refine Prod.ext rfl ?_
  change vertex q x + hop (shape n d) i b = vertex (flip q i) x
  funext j
  by_cases hj : j = i
  · subst j
    have hh (a : ℕ) (h : a = 2) (e f : Bool) :
        (if e then (1:ZMod a) else 0) + (if f then -1 else 1) =
          if (!e) then 1 else 0 := by
      subst a
      revert e f
      decide
    have ht := hh (shape n d i) (by simp [shape,hi]) (q.val i) b
    cases b <;> simpa [vertex,hop,unit,hi,flip_at q hi] using ht
  · cases b <;> simp [vertex,hop,unit,hj,flip_other q hj]

theorem base_along (q : Sheet d) (x : Box n) :
    move (base n d (q,x)) d false = base n d (q,x + unit n d) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · change Function.update x d 0 = Function.update (x + unit n d) d 0
    funext j
    by_cases hj : j = d
    · subst j; rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne hj,Function.update_of_ne hj]; simp [unit,hj]
  · change vertex q x + unit (shape n d) d = vertex q (x + unit n d)
    funext j
    by_cases hj : j = d
    · subst j
      have hh (a b : ℕ) (h : a = b) (y : ZMod a) :
          (y.cast : ZMod b) + 1 = (y+1).cast := by subst a; simp [ZMod.cast_id]
      simp only [vertex,Pi.add_apply,unit,ite_true]
      exact hh _ _ (by simp [shape]) _
    · simp [vertex,hj,unit]

theorem cancel_move (v : L × Box m) (i : Axis) (b : Bool) :
    move (move v i b) i (!b) = v := by
  simp [move,hop_not]

def terminal (n : Axis → ℕ) (d : Axis) :
    Atlas d (Seams.cut (Seams.full n) d) (Line n d) (shape n d) where
  chart := Equiv.ofBijective _ ⟨base_inj n d,base_surj n d⟩
  forward q x i := by
    change move (base n d (q,x)) i (q.val i) =
      if Seams.cut (Seams.full n) d x i then base n d (flip q i,x) else base n d (q,x + unit n i)
    by_cases h : i = d
    · subst i
      rw [ite_eq_right (show ¬Seams.cut (Seams.full n) d x d from fun hh => hh.1 rfl),q.property,base_along]
    · rw [ite_eq_left (show Seams.cut (Seams.full n) d x i from ⟨h,trivial⟩),base_across q _ h]
  backward q x i := by
    change move (base n d (q,x + unit n i)) i (!(q.val i)) =
      if Seams.cut (Seams.full n) d x i then base n d (flip q i,x + unit n i) else base n d (q,x)
    by_cases h : i = d
    · subst i
      rw [ite_eq_right (show ¬Seams.cut (Seams.full n) d x d from fun hh => hh.1 rfl),q.property,← base_along q x,cancel_move]
    · rw [ite_eq_left (show Seams.cut (Seams.full n) d x i from ⟨h,trivial⟩),base_across q _ h]
  open_axis x := fun h => h.1 rfl
  flat _ _ _ _ := Iff.rfl

end Tube
end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge
