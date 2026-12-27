import Mettapedia.QuantumTheory.YangMills.CenteredTubeLift

/-!
# Ordered path means inside a periodic tube

An extension of the field can be changed arbitrarily away from
the original sheet. Every prescribed output link sees exactly its
original mean, including its length. This uses the order of every
connector and the exact coordinates of the two adjacent cells.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge.Tube.Atlas

open CenteredConnectors CenteredWords CenteredTileBound
open WilsonPathDispersion (Letter Word)
open SU2WilsonBlockPilot (SU2)

variable {d i j : Axis} {n m : Axis → ℕ} {L : Type} {S : Seams n} {k : ℕ}

abbrev Fields (L : Type) (n : Axis → ℕ) := L → Field (Box n) SU2

def Records (C : Atlas d S L m) (U : Field (Box n) SU2) (W : Fields L m) : Prop :=
  ∀ x i, ¬S x i →
    W (C.chart (straight d,x)).1 ((C.chart (straight d,x)).2,i) = U (x,i)

variable {C : Atlas d S L m} {U : Field (Box n) SU2} {W : Fields L m}

theorem ahead (C : Atlas d S L m) {x : Box n} (h : ¬S x i) :
    C.chart (straight d,x + unit n i) =
      ((C.chart (straight d,x)).1,(C.chart (straight d,x)).2 + unit m i) := by
  have he := C.forward (straight d) x i
  rw [ite_eq_right h] at he
  exact he.symm

theorem internal {x : Box n} {l : L} {y : Box m}
    (ha : C.chart (straight d,x) = (l,y))
    (hb : C.chart (straight d,x + unit n i) = (l,y + unit m i)) : ¬S x i := by
  intro hi
  have hn : i ≠ d := by rintro rfl; exact C.open_axis x hi
  have he := C.forward (straight d) x i
  rw [ite_eq_left hi,ha] at he
  have hq := (Prod.mk.inj (C.chart.injective (he.symm.trans hb.symm))).1
  have h := congrArg (fun q : Sheet d => q.val i) hq
  rw [flip_at _ hn] at h
  exact (Bool.not_eq_self _).mp h

theorem Records.edge (h : C.Records U W) {x : Box n} {l : L} {y : Box m}
    (ha : C.chart (straight d,x) = (l,y))
    (hb : C.chart (straight d,x + unit n i) = (l,y + unit m i)) :
    W l (y,i) = U (x,i) := by
  simpa only [ha] using h x i (internal ha hb)

theorem Records.letter (h : C.Records U W) {x : Box n} {l : L} {y : Box m}
    (a : Letter) (ha : C.chart (straight d,x) = (l,y))
    (hb : C.chart (straight d,x + delta (unit n) a) = (l,y + delta (unit m) a)) :
    CenteredWords.read (unit m) (W l) y a = CenteredWords.read (unit n) U x a := by
  rcases a with ⟨i,_|_⟩
  · exact h.edge ha hb
  · simp only [delta,ite_true,← sub_eq_add_neg] at hb
    exact congrArg Inv.inv (h.edge (i := i) hb (by simpa using ha))

theorem Records.word (h : C.Records U W) {x : Box n} {l : L} {y : Box m}
    (w : Word) (hw : ∀ u v, w = u ++ v →
      C.chart (straight d,x + lengthVec (unit n) u) = (l,y + lengthVec (unit m) u)) :
    run (unit m) (W l) y w = run (unit n) U x w := by
  induction w generalizing x y with
  | nil => rfl
  | cons a t ih =>
    have hh (u v) (he : t = u ++ v) :
        C.chart (straight d,x + delta (unit n) a + lengthVec (unit n) u) =
          (l,y + delta (unit m) a + lengthVec (unit m) u) := by
      simpa only [lengthVec,List.map_cons,List.sum_cons,add_assoc] using
        hw (a::u) v (by rw [he]; rfl)
    rw [run,run,h.letter a (by simpa [lengthVec] using hw [] (a::t) rfl)
      (by simpa [lengthVec] using hh [] t rfl),ih hh]

variable [∀ i, NeZero (n i)] [∀ i, NeZero (m i)]

theorem positive_point (C : Atlas d S L m) (x : Box n) {z : Site} (hz : z ∈ tile k) :
    (C.lift k).chart (straight d,point k n x z) =
      ((C.chart (straight d,x)).1,point k m (C.chart (straight d,x)).2 z) := by
  change C.refineChart k _ = _
  rw [C.point_chart _ _ hz, show offset (straight d) z = z by funext i; simp [offset,straight]]
  rfl

private theorem walk_point (k : ℕ) (n : Axis → ℕ) (x : Box n) (w : Word) :
    anchor k n x + lengthVec (unit (dilate k n)) w = point k n x (lengthVec basis w) := by
  funext j
  rw [Pi.add_apply,Exterior.length_cast]
  rfl

variable {F : Field (Box (dilate k n)) SU2} {G : Fields L (dilate k m)}

theorem Records.connector (h : (C.lift k).Records F G) (x : Box n) {p : Choice}
    (hp : p ∈ paths k) :
    run (unit (dilate k m)) (G (C.chart (straight d,x)).1)
      (anchor k m (C.chart (straight d,x)).2) (CenteredWords.connector p) =
    run (unit (dilate k n)) F (anchor k n x) (CenteredWords.connector p) := by
  refine h.word _ fun u v he => ?_
  rw [walk_point,walk_point]
  apply C.positive_point
  apply mem_tile.mpr
  intro i
  have := (prefix_visits p u v he i).1
  have := mem_tile.mp (mem_product.mp hp).1 i
  omega

private def walk (z : Site) (i : Axis) (j : ℤ) := fun h => z h + if h = i then j else 0

private theorem along (k : ℕ) (n : Axis → ℕ) (x : Box n) (z : Site) (i : Axis) (j : ℕ) :
    point k n x z + j • unit (dilate k n) i = point k n x (walk z i j) := by
  funext l
  by_cases h : l = i <;> simp [point,unit,walk,h,add_assoc]

private theorem beyond (k : ℕ) (n : Axis → ℕ) (x : Box n) (z : Site) (i : Axis) (j : ℕ) :
    point k n x (walk z i j) =
    point k n (x + unit n i) (walk z i (j - ((2*k+1:ℕ):ℤ))) := by
  have ht : anchor k n (x + unit n i) =
      anchor k n x + (2*k+1) • unit (dilate k n) i := (rectangle k n).step x i
  unfold point
  rw [ht]
  funext l
  by_cases h : l = i <;> simp [unit,walk,h]
  ring

theorem crossing_point (C : Atlas d S L m) {x : Box n} (hi : ¬S x i)
    {z : Site} (hz : z ∈ tile k) (j : ℕ) (hj : j ≤ 2*k+1) :
    (C.lift k).chart (straight d,point k n x z + j • unit (dilate k n) i) =
      ((C.chart (straight d,x)).1,
        point k m (C.chart (straight d,x)).2 z + j • unit (dilate k m) i) := by
  rw [along,along]
  have ha (l) := mem_tile.mp hz l
  by_cases hh : z i + j ≤ k
  · apply C.positive_point
    refine mem_tile.mpr fun l => ?_
    have := ha l
    unfold walk
    split <;> grind
  · have hm : walk z i (j - ((2*k+1:ℕ):ℤ)) ∈ tile k := by
      refine mem_tile.mpr fun l => ?_
      have := ha l
      unfold walk
      split <;> grind
    rw [beyond,beyond,C.positive_point _ hm,C.ahead hi]

private theorem cross_prefix {k : ℕ} {u v : Word} (he : cross k (i,false) = u ++ v)
    (n : Axis → ℕ) :
    lengthVec (unit (dilate k n)) u = u.length • unit (dilate k n) i ∧ u.length ≤ 2*k+1 := by
  have hl := congrArg List.length he
  simp only [cross,List.length_replicate,List.length_append] at hl
  have ht := congrArg (List.take u.length) he
  rw [List.take_left, cross, List.take_replicate, min_eq_left (by omega)] at ht
  refine ⟨?_,by omega⟩
  conv => lhs; rw [← ht]
  simp [lengthVec,delta]

theorem Records.path (h : (C.lift k).Records F G) {x : Box n} (hi : ¬S x i)
    {p : Choice} (hp : p ∈ paths k) :
    CenteredWords.path (unit (dilate k m)) k (G (C.chart (straight d,x)).1)
      (anchor k m (C.chart (straight d,x)).2) (i,false) p =
    CenteredWords.path (unit (dilate k n)) k F (anchor k n x) (i,false) p := by
  have ht (n : Axis → ℕ) (x : Box n) : anchor k n (x + unit n i) =
      anchor k n x + vector (unit (dilate k n)) k (i,false) := (rectangle k n).step x i
  have hh := h.connector (x + unit n i) hp
  rw [C.ahead hi] at hh
  simp only [CenteredWords.path,connector_point,← ht]
  rw [h.connector x hp,hh]
  refine congrArg (fun y => _ * y * _) (h.word _ ?_)
  intro u v he
  rw [(cross_prefix he n).1,(cross_prefix he m).1]
  exact C.crossing_point hi (mem_product.mp hp).1 _ (cross_prefix he n).2

theorem Records.center (h : (C.lift k).Records F G) {x : Box n} (hi : ¬S x i) :
    (rectangle k m).center (G (C.chart (straight d,x)).1) ((C.chart (straight d,x)).2,i) =
      (rectangle k n).center F (x,i) := by
  unfold Block.center mean WilsonCenteredPaths.average
  exact congrArg _ (sum_congr rfl fun p hh => congrArg SU2WilsonCoordinates.quaternion
    (h.path hi hh))

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge.Tube.Atlas
