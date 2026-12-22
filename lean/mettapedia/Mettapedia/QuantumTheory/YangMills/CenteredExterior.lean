import Mettapedia.QuantumTheory.YangMills.CenteredTileMoment

/-!
# Exterior dependence of the centered Wilson block

Remove links incident to a set of vertices. Every connector stays in
one cell and the straight part of a crossing visits just the cells of
the two endpoints. This includes negative connector segments and
periodic seams. The result applies to removed sets of arbitrary shape.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior

open CenteredConnectors CenteredWords
open WilsonPathDispersion (Word Letter)
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (cell cellCoord_cast cell_box box)
open CenteredTileBound (point connector_point)

variable {n : Axis → ℕ} {k : ℕ} {E : Type*} [Group E]

def touches (O : Set (Box n)) (l : Box n × Axis) : Prop :=
  l.1 ∈ O ∨ l.1 + unit n l.2 ∈ O

def Agree (O : Set (Box n)) (U V : Field (Box n) E) : Prop :=
  ∀ l, ¬ touches O l → U l = V l

theorem Agree.read_eq {O : Set (Box n)} {U V : Field (Box n) E} (h : Agree O U V)
    (x : Box n) (a : Letter) (hx : x ∉ O) (hy : x + delta (unit n) a ∉ O) :
    CenteredWords.read (unit n) U x a = CenteredWords.read (unit n) V x a := by
  rcases a with ⟨i,_|_⟩
  · exact h (x,i) (not_or.mpr ⟨hx,hy⟩)
  · have hs : x - unit n i ∉ O := by simpa [delta, sub_eq_add_neg] using hy
    exact congrArg Inv.inv (h (x-unit n i,i) (not_or.mpr ⟨hs, by simpa using hx⟩))

theorem Agree.run_eq {O : Set (Box n)} {U V : Field (Box n) E} (h : Agree O U V)
    (x : Box n) (w : Word)
    (hw : ∀ l r, w = l ++ r → x + lengthVec (unit n) l ∉ O) :
    run (unit n) U x w = run (unit n) V x w := by
  induction w generalizing x with
  | nil => rfl
  | cons a t ih =>
    have hh (l r) (he : t = l ++ r) :
        x + delta (unit n) a + lengthVec (unit n) l ∉ O := by
      simpa only [lengthVec,List.map_cons,List.sum_cons,add_assoc] using
        hw (a::l) r (by rw [he]; rfl)
    rw [run,run,h.read_eq x a (by simpa [lengthVec] using hw [] (a::t) rfl)
      (by simpa [lengthVec] using hh [] t rfl),ih _ hh]

theorem length_cast (w : Word) (i : Axis) :
    lengthVec (unit n) w i = ((lengthVec basis w i : ℤ) : ZMod (n i)) := by
  induction w with
  | nil => simp [lengthVec]
  | cons a t ih =>
    change (delta (unit n) a + lengthVec (unit n) t) i = _
    rw [Pi.add_apply,ih]
    rcases a with ⟨j,_|_⟩ <;> by_cases hj : i = j <;>
      simp [lengthVec,delta,basis,unit,hj]

def parent (k : ℕ) (n : Axis → ℕ) :=
  cell (b := 2*k+1) (n := n) (fun _ => k)

variable [∀ i, NeZero (n i)]

theorem parent_point (x : Box n) {z : Site} (hz : z ∈ tile k) :
    parent k n (point k n x z) = x := by
  funext i
  have h (u : ℤ) : scale (2*k+1) (n i) u =
      ((2*k+1 : ℕ) : ZMod ((2*k+1)*n i)) * u := by simp [scale]
  have hc : scale (2*k+1) (n i) (x i) =
      (((2*k+1:ℕ) * ((x i).val:ℤ) : ℤ) : ZMod ((2*k+1)*n i)) := by
    simpa using h (x i).val
  have hi := mem_tile.mp hz i
  have hp : (0 : ℤ) < (2*k+1 : ℕ) := by positivity
  have hd : (z i + k) / ((2*k+1:ℕ) : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  simp only [parent,cell,point,anchor,Pi.add_apply,hc,add_assoc]
  rw [← Int.cast_natCast (R := ZMod ((2*k+1)*n i)) k, ← Int.cast_add, ← Int.cast_add, cellCoord_cast,
    add_comm, Int.add_mul_ediv_left _ _ hp.ne', hd]
  simp

theorem parent_box (x : Box (dilate k n)) (r : ℕ) {y : Box (dilate k n)}
    (hy : y ∈ box r x) : parent k n y ∈ box r (parent k n x) :=
  cell_box _ (Mettapedia.Combinatorics.PolymerGas.CoverBox.mono
    (by nlinarith : r ≤ (2*k+1)*r) x hy)

theorem parent_connector (x : Box n) {p : Choice} (hp : p ∈ paths k)
    (u v : Word) (he : connector p = u ++ v) :
    parent k n (anchor k n x + lengthVec (unit (dilate k n)) u) = x := by
  have hh : lengthVec basis u ∈ tile k := by
    apply mem_tile.mpr
    intro i
    have := (prefix_visits p u v he i).1
    have := mem_tile.mp (mem_product.mp hp).1 i
    omega
  have hu : anchor k n x + lengthVec (unit (dilate k n)) u =
      point k n x (lengthVec basis u) := by
    funext j
    rw [Pi.add_apply, length_cast]
    rfl
  rw [hu,parent_point _ hh]

theorem parent_straight (x : Box n) (i : Axis) {z : Site} (hz : z ∈ tile k)
    (j : ℕ) (hj : j ≤ 2*k+1) :
    let y := point k n x z + j • unit (dilate k n) i
    parent k n y = x ∨ parent k n y = x + unit n i := by
  let z' (t : ℤ) := fun l => z l + if l = i then t else 0
  have ha (l) := mem_tile.mp hz l
  have he (t : ℕ) :
      point k n x z + t • unit (dilate k n) i = point k n x (z' t) := by
    funext l
    by_cases h : l = i <;> simp [point,unit,z',h,add_assoc]
  dsimp only
  rw [he]
  by_cases hh : z i + j ≤ k
  · left
    apply parent_point
    refine mem_tile.mpr fun l => ?_
    have := ha l
    dsimp only [z']
    split <;> grind
  · right
    have hc : point k n x (z' j) = point k n (x + unit n i) (z' (j - ((2*k+1:ℕ):ℤ))) := by
      have ht : anchor k n (x + unit n i) =
          anchor k n x + (2*k+1) • unit (dilate k n) i := (rectangle k n).step x i
      unfold point
      rw [ht]
      funext l
      by_cases h : l = i <;> simp [unit,z',h]
      ring
    rw [hc]
    apply parent_point
    refine mem_tile.mpr fun l => ?_
    have := ha l
    dsimp only [z']
    split <;> grind

theorem parent_cross (x : Box n) (i : Axis) {z : Site} (hz : z ∈ tile k)
    (u v : Word) (he : cross k (i,false) = u ++ v) :
    let y := point k n x z + lengthVec (unit (dilate k n)) u
    parent k n y = x ∨ parent k n y = x + unit n i := by
  have hl := congrArg List.length he
  simp only [cross,List.length_replicate,List.length_append] at hl
  have ht := congrArg (List.take u.length) he
  rw [List.take_left, cross, List.take_replicate, min_eq_left (by omega)] at ht
  have hv : lengthVec (unit (dilate k n)) u = u.length • unit (dilate k n) i := by
    conv => lhs; rw [← ht]
    simp [lengthVec,delta]
  dsimp only
  rw [hv]
  exact parent_straight x i hz _ (by omega)

theorem path_eq {O : Set (Box (dilate k n))} {P : Set (Box n)}
    (hp : Set.MapsTo (parent k n) O P) {U V : Field (Box (dilate k n)) E}
    (h : Agree O U V) (x : Box n) (i : Axis) (hl : ¬ touches P (x,i))
    {p : Choice} (hv : p ∈ paths k) :
    path (unit (dilate k n)) k U (anchor k n x) (i,false) p =
    path (unit (dilate k n)) k V (anchor k n x) (i,false) p := by
  have h1 := (not_or.mp hl).1
  have h2 := (not_or.mp hl).2
  have ht : anchor k n (x + unit n i) = anchor k n x + vector (unit (dilate k n)) k (i,false) :=
    (rectangle k n).step x i
  simp only [path,connector_point,← ht]
  rw [h.run_eq _ (connector p) (fun u v he ho =>
    h1 (parent_connector x hv u v he ▸ hp ho))]
  rw [h.run_eq _ (connector p) (fun u v he ho =>
    h2 (parent_connector (x + unit n i) hv u v he ▸ hp ho))]
  refine congrArg (fun y => _ * y * _) (h.run_eq _ _ ?_)
  intro u v he ho
  have hm := hp ho
  rcases parent_cross x i (mem_product.mp hv).1 u v he with hs|hs
  · exact h1 (hs ▸ hm)
  · exact h2 (hs ▸ hm)

theorem center_eq {O : Set (Box (dilate k n))} {P : Set (Box n)}
    (hp : Set.MapsTo (parent k n) O P) {U V : Field (Box (dilate k n)) SU2}
    (h : Agree O U V) {l : Box n × Axis} (hl : ¬ touches P l) :
    (rectangle k n).center U l = (rectangle k n).center V l := by
  unfold Block.center mean WilsonCenteredPaths.average
  exact congrArg _ (sum_congr rfl fun p hh => congrArg SU2WilsonCoordinates.quaternion
    (path_eq hp h l.1 l.2 hl hh))

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior
