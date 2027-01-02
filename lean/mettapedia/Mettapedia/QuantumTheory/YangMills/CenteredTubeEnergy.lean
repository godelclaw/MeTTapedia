import Mettapedia.QuantumTheory.YangMills.CenteredTube
import Mettapedia.QuantumTheory.YangMills.CenteredTileSource

/-!
# Reflection of the initial field of a tube

The eight sheets have the same internal energy. Reflected links carry
inverses in their reversed directions. Put the identity on the crossing
edges. All the plaquettes at a fold then have trivial holonomy.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge.Tube

open CenteredConnectors CenteredWords CenteredTileBound
open CenteredTileBound.Exchange (face_square faces)
open WilsonPathDispersion (Letter)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential)
open WilsonBianchi (potential_inverse)

variable {d i j : Axis} {n m : Axis → ℕ} {L : Type} {S : Seams n}

def start (x : Box n) (i : Axis) (b : Bool) : Box n :=
  if b then x - unit n i else x

theorem parallel (hs : Seams.Flat S) (h : i ≠ j) (x : Box n) (b c : Bool) :
    S (start (start x j c) i b) i ↔ S (start x i b) i := by
  cases c
  · rfl
  · have he := hs (start x i b - unit n j) i j h
    rw [sub_add_cancel] at he
    cases b <;> simpa [start,sub_right_comm x (unit n j) (unit n i)] using he.symm

theorem parallel_hop (hs : Seams.Flat S) (h : i ≠ j) (x : Box n) (b c : Bool) :
    S (start (x + hop n j c) i b) i ↔ S (start x i b) i := by
  cases c
  · have he := hs (start x i b) i j h
    cases b
    · exact he
    · simpa [hop,start,add_sub_right_comm] using he
  · simpa [start,hop,← sub_eq_add_neg] using parallel hs h x b true

theorem potential_move (U : Field (Box n) SU2) (x : Box n) (i : Axis) (b : Bool) (a : Letter) :
    potential (face (unit n) U x (i,b) a) =
      potential (face (unit n) U (start x i b) (i,false) a) := by
  cases b
  · rfl
  · simpa only [start,ite_true,delta,Bool.false_eq_true,ite_false,sub_add_cancel,
      WilsonPathDispersion.back,Bool.not_false] using
      face_back (unit n) U (x - unit n i) (i,false) a

theorem potential_both (U : Field (Box n) SU2) (x : Box n) (i j : Axis) (b c : Bool) :
    2 * potential (face (unit n) U x (i,b) (j,c)) =
      (front U (start (start x i b) j c) i j)^2 := by
  rw [potential_move U x, face_swap _ _ _ (j,c),potential_inverse,
    potential_move U _ j, face_swap _ _ _ (i,false),potential_inverse, face_square]

def view (S : Seams n) (U : Field (Box n) SU2) (q : Sheet d) (x : Box n) (i : Axis) :=
  if S (start x i (q.val i)) i then (1:SU2) else CenteredWords.read (unit n) U x (i,q.val i)

namespace Atlas

variable (C : Atlas d S L m)

/-- Pull back the field into all tubes, using the identity across a fold. -/
def reflect (U : Field (Box n) SU2) (l : L) : Field (Box m) SU2 :=
  fun e => let w := C.chart.symm (l,e.1)
           view S U w.1 w.2 e.2

theorem reflect_eq (U : Field (Box n) SU2) (q : Sheet d) (x : Box n) (i : Axis) :
    C.reflect U (C.chart (q,x)).1 ((C.chart (q,x)).2,i) = view S U q x i := by
  simp [reflect]

theorem next (q : Sheet d) (x : Box n) (i : Axis) :
    move (C.chart (q,x)) i false =
      if S (start x i (q.val i)) i then C.chart (flip q i,x)
      else C.chart (q,x + hop n i (q.val i)) := by
  cases hh : q.val i
  · have he := C.forward q x i
    rw [hh] at he
    exact he
  · have he := C.backward q (x-unit n i) i
    rw [hh,sub_add_cancel] at he
    simpa [hop,start,sub_eq_add_neg] using he

theorem view_move (U : Field (Box n) SU2) (q : Sheet d) (x : Box n) (h : i ≠ j) :
    C.reflect U (C.chart (q,x)).1 ((C.chart (q,x)).2 + unit m i,j) =
      if S (start x i (q.val i)) i then view S U q x j
      else view S U q (x + hop n i (q.val i)) j := by
  let f (z : L × Box m) := C.reflect U z.1 (z.2,j)
  change f (move (C.chart (q,x)) i false) = _
  rw [C.next]
  split <;> simp only [f,reflect_eq,view,flip_other q h.symm]

theorem reflected_face (U : Field (Box n) SU2) (q : Sheet d) (x : Box n) (i j : Axis) :
    (front (C.reflect U (C.chart (q,x)).1) (C.chart (q,x)).2 i j)^2 =
       charge (Seams.inside S) U (start (start x i (q.val i)) j (q.val j)) i j := by
  by_cases hij : i = j
  · subst j
    simp [charge,same_axis]
  have hji : j ≠ i := Ne.symm hij
  have hi := parallel C.flat hij (start x i (q.val i)) false (q.val j)
  change S (start (start x i (q.val i)) j (q.val j)) i ↔ S (start x i (q.val i)) i at hi
  have hj := parallel C.flat hji x (q.val j) (q.val i)
  rw [charge,Seams.inside,hi,hj]
  have hp := parallel_hop C.flat hij x (q.val i) (q.val j)
  have ht := parallel_hop C.flat hji x (q.val j) (q.val i)
  by_cases ha : S (start x i (q.val i)) i
  · rw [two_paths, C.reflect_eq,C.reflect_eq,C.view_move U q x hij,C.view_move U q x hji]
    simp [view,ha,hp,gap]
  by_cases hb : S (start x j (q.val j)) j
  · rw [two_paths, C.reflect_eq,C.reflect_eq,C.view_move U q x hij,C.view_move U q x hji]
    simp [view,hb,ht,gap]
  rw [ite_eq_left ⟨ha,hb⟩,face_square,← potential_both]
  refine congrArg (fun g : SU2 => 2 * potential g) ?_
  simp only [face,CenteredWords.read,delta,Bool.false_eq_true,ite_false,reflect_eq,
    C.view_move U q x hij,C.view_move U q x hji,ite_eq_right ha,ite_eq_right hb]
  simp only [view,hp,ht,ite_eq_right ha,ite_eq_right hb]
  rfl

theorem plane_sheet [∀ i, NeZero (n i)]
    (U : Field (Box n) SU2) (q : Sheet d) (i j : Axis) :
    ∑ x, (front (C.reflect U (C.chart (q,x)).1) (C.chart (q,x)).2 i j)^2 =
      ∑ x, charge (Seams.inside S) U x i j := by
  simp_rw [C.reflected_face]
  let e (l : Axis) : Box n ≃ Box n :=
    if q.val l then Equiv.subRight (unit n l) else Equiv.refl _
  refine Fintype.sum_equiv ((e i).trans (e j)) _ _ fun x => ?_
  cases hi : q.val i <;> cases hj : q.val j <;> simp [e,start,hi,hj]

/-- Every internal face is charged eight times and every crossing
face costs zero. -/
theorem reflected_energy [Fintype L] [∀ i, NeZero (n i)] [∀ i, NeZero (m i)]
    (U : Field (Box n) SU2) :
    ∑ l, faces (C.reflect U l) univ 2 = 8 * energy (Seams.inside S) U := by
  let f (z : L × Box m) := ∑ i, ∑ j, (front (C.reflect U z.1) z.2 i j)^2
  have hu : ∀ l, faces (C.reflect U l) univ 2 = ∑ y, f (l,y) :=
    fun l => Exchange.reorder _ _
  rw [sum_congr rfl fun l _ => hu l,← Fintype.sum_prod_type f,← Equiv.sum_comp C.chart,
    Fintype.sum_prod_type]
  have he (q : Sheet d) : ∑ x, f (C.chart (q,x)) = energy (Seams.inside S) U := by
    unfold f energy
    rw [sum_comm, sum_comm (s := (univ : Finset (Box n))) (t := (univ : Finset Axis))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm,sum_comm (s := (univ : Finset (Box n))) (t := (univ : Finset Axis))]
    exact sum_congr rfl fun j _ => C.plane_sheet U q i j
  simp only [he,sum_const,card_univ,count,nsmul_eq_mul,Nat.cast_ofNat]

end Atlas
end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge.Tube
