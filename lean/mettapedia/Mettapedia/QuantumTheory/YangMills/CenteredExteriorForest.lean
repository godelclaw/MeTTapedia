import Mettapedia.QuantumTheory.YangMills.CenteredExteriorTangent
import Mettapedia.QuantumTheory.YangMills.CenteredCellTree

/-!
# Choosing the forest around a puncture

Keep the ranked trees on all surviving cells. Each remaining exterior
site selects just one positive edge in the exterior. In the lift its
height decreases until a surviving cell is reached. The selection
depends only on the geometry.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior.Cube

open CenteredConnectors CenteredWords CenteredTileBound
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)
open PuncturedGauge (block top Width shift)
open CellGauge (point_step tip height marked marked_at offset_at)
open Mettapedia.ProbabilityTheory

variable {n : Axis → ℕ} {R k : ℕ} {o x : Box (dilate k n)}

def fringe (k R : ℕ) {n : Axis → ℕ} (o x : Box (dilate k n)) : Prop :=
  x ∉ box R o ∧ parent k n x ∈ box R (parent k n o)

def depth (k R : ℕ) := 8 * liftSize k R + 1 + 4*k

structure Attachment (k R : ℕ) {n : Axis → ℕ} (o : Box (dilate k n)) where
  dir : Box (dilate k n) → Axis
  level : Box (dilate k n) → ℕ
  bound : ∀ x, fringe k R o x → level x ≤ 8 * liftSize k R
  step : ∀ x, fringe k R o x → x + unit _ (dir x) ∉ box R o ∧
    (fringe k R o (x + unit _ (dir x)) → level (x + unit _ (dir x)) < level x)

private theorem leaves {m : ℕ} (hm : R ≤ m) (hn : ∀ i, 2*m+1 < n i)
    (u : Box n) (z : Site) (hz : z ∈ block m) (ho : shift u z ∉ box R u) :
    ∃ i, shift u z + unit n i ∉ box R u := by
  have hh : ¬ ∀ i, |z i| ≤ (R:ℤ) := fun h =>
    ho (PuncturedGauge.box_eq.mpr ⟨z,PuncturedGauge.mem_block.mpr h,rfl⟩)
  obtain ⟨j,hj⟩ := not_forall.mp hh
  obtain ⟨i,hi⟩ : ∃ i : Axis, i ≠ j := exists_ne j
  refine ⟨i,fun h => ?_⟩
  obtain ⟨y,hy,he⟩ := PuncturedGauge.box_eq.mp h
  have hs := PuncturedGauge.shift_edge hn u hz (PuncturedGauge.block_mono hm hy) i he.symm
  have ht := PuncturedGauge.mem_block.mp hy j
  rw [← hs,PuncturedGauge.add_at,ite_eq_right hi.symm,add_zero] at ht
  exact hj ht

variable [∀ i, NeZero (n i)]

theorem attachment (o : Box (dilate k n)) (hn : ∀ i, 2*liftSize k R+1 < dilate k n i) :
    Nonempty (Attachment k R o) := by
  let m := liftSize k R
  have ht (x : Box (dilate k n)) (hx : fringe k R o x) :
      ∃ z ∈ block m, shift o z = x := PuncturedGauge.box_eq.mp (preimage_box hx.2)
  let a (x : Box (dilate k n)) := if h : fringe k R o x then (ht x h).choose else 0
  have ha (x) (hx : fringe k R o x) : a x ∈ block m ∧ shift o (a x) = x := by
    simpa only [a,dite_eq_left hx] using (ht x hx).choose_spec
  have hs (x) (hx : fringe k R o x) : ∃ i, x + unit _ i ∉ box R o := by
    obtain ⟨hz,he⟩ := ha x hx
    simpa only [he] using leaves (liftSize_ge k R) hn o (a x) hz (by rw [he]; exact hx.1)
  let dir (x) := if h : fringe k R o x then (hs x h).choose else 0
  refine ⟨⟨dir,fun x => PuncturedGauge.height (a x) (top m),?_,?_⟩⟩
  · intro x hx
    have hu := (ha x hx).1
    have hw : Width m (a x) (top m) :=
      fun i => (sub_le_sub_left (hu.1 i) _).trans (PuncturedGauge.width m i)
    exact_mod_cast PuncturedGauge.short_height hw le_rfl
  · intro x hx
    constructor
    · simpa only [dir,dite_eq_left hx] using (hs x hx).choose_spec
    · intro hy
      obtain ⟨hu,he⟩ := ha x hx
      obtain ⟨hv,hf⟩ := ha _ hy
      have hh := PuncturedGauge.shift_edge hn o hu hv (dir x) (by rw [he,hf])
      have hl := PuncturedGauge.previous (b := top m) (dir x) (hh.symm ▸ hv.2 : a x + basis (dir x) ≤ top m)
      rw [hl,hh]
      exact Nat.lt_succ_self _

omit [∀ i, NeZero (n i)] in
theorem FixedPath.prepend {S : Set (Box n)} {U : Field (Box n) SU2}
    {x y z : Box n} {m : ℕ} (p : FixedPath S U m y z) (hx : x ∈ S)
    (e : ∃ i, (y = x + unit n i ∧ U (x,i) = 1) ∨ (x = y + unit n i ∧ U (y,i) = 1)) :
    FixedPath S U (m+1) x z := by
  induction p with
  | start hy => exact (FixedPath.start hx).edge hy e
  | edge _ hz he ih => exact (ih e).edge hz he

variable {U : Field (Box (dilate k n)) SU2} {r : Box n → Rank}

private theorem decrease (r : Rank) {w : Site} (hw : w ∈ tile k) (h : w ≠ 0) :
    ∃ v ∈ tile k, shell w = shell v + 1 ∧ ∃ i,
      (∀ j, r i < r j → w j = 0 ∧ v j = 0) ∧ (w + basis i = v ∨ v + basis i = w) := by
  let S := univ.filter fun i => w i ≠ 0
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image S r hs
  have hne := (mem_filter.mp hj).2
  let v := Function.update w j (if 0 < w j then w j - 1 else w j + 1)
  have same (i) (hi : i ≠ j) : v i = w i := Function.update_of_ne hi _ _
  have vj : v j = if 0 < w j then w j - 1 else w j + 1 := Function.update_self _ _ _
  have hjw := mem_tile.mp hw j
  refine ⟨v,mem_tile.mpr ?_,?_,j,?_,?_⟩
  · intro i
    by_cases hi : i = j
    · subst i; rw [vj]; split <;> omega
    · rw [same _ hi]; exact mem_tile.mp hw i
  · rw [shell,shell,← sum_erase_add _ _ (mem_univ j),
      ← sum_erase_add _ (fun i => |v i|) (mem_univ j)]
    rw [sum_congr (s₂ := univ.erase j) (g := fun i => |v i|) rfl
      (fun i hi => congrArg abs (same i (mem_erase.mp hi).1).symm),vj]
    split <;> simp only [abs_eq_max_neg] <;> omega
  · intro i hi
    have hz : w i = 0 := by
      by_contra he
      exact hi.not_ge (hmax i (mem_filter.mpr ⟨mem_univ _,he⟩))
    exact ⟨hz,(same i (by rintro rfl; exact lt_irrefl _ hi)).trans hz⟩
  · by_cases ha : 0 < w j
    · right
      funext i
      rw [CellGauge.shift]
      by_cases hi : i = j
      · subst i; rw [vj,ite_eq_left ha,ite_eq_left rfl]; omega
      · simp [hi,same i hi]
    · left
      funext i
      rw [CellGauge.shift]
      by_cases hi : i = j
      · subst i; rw [vj,ite_eq_right ha,ite_eq_left rfl]
      · simp [hi,same i hi]

def retained (k R : ℕ) {n : Axis → ℕ} (o x : Box (dilate k n)) : Prop :=
  ∃ u ∉ box R (parent k n o), x = anchor k n u

abbrev Mobile (k R : ℕ) {n : Axis → ℕ} (o : Box (dilate k n)) :=
  {x // x ∉ box R o ∧ ¬ retained k R o x}

namespace Attachment

variable (A : Attachment k R o)

def rank (x : Box (dilate k n)) : ℕ :=
  if fringe k R o x then 4*k + 1 + A.level x else height k n x

theorem height_le (k : ℕ) (x : Box (dilate k n)) : height k n x ≤ 4*k := by
  let z := CellGauge.offset k n x
  have hz : z ∈ tile k := (CellGauge.splitCell k n x).2.property
  have ha (i : Axis) : |z i| ≤ (k:ℤ) := abs_le.mpr (mem_tile.mp hz i)
  have he : shell z ≤ ((4*k:ℕ):ℤ) := by
    refine (sum_le_sum (s := univ) (fun i _ => ha i)).trans ?_
    simp [Axis]
  exact Int.toNat_le.mpr he

theorem rank_le (x : Box (dilate k n)) : A.rank x ≤ depth k R := by
  rw [rank,depth]
  split
  next h => have := A.bound x h; omega
  · have := height_le k x; omega

/-- At each movable vertex, one of the original cell-tree links
or the chosen positive link of the fringe. -/
structure Pointer (r : Box n → Rank) (x : Mobile k R o) where
  next : Box (dilate k n)
  edge : ↥(links R o)
  lower : A.rank next < A.rank x
  sides : (edge.val.1 = x ∧ tip edge.val = next) ∨ (edge.val.1 = next ∧ tip edge.val = x)
  cell : ¬ fringe k R o x → marked k r edge.val ∧ parent k n edge.val.1 = parent k n x
  added : fringe k R o x → edge.val = (x.val,A.dir x)

theorem pointer (r : Box n → Rank) (x : Mobile k R o) : Nonempty (A.Pointer r x) := by
  obtain ⟨x,hx,hr⟩ := x
  by_cases hf : fringe k R o x
  · have hs := A.step x hf
    let l : ↥(links R o) := ⟨(x,A.dir x),mem_links.mpr ⟨hx,hs.1⟩⟩
    refine ⟨⟨x+unit _ (A.dir x),l,?_,Or.inl ⟨rfl,rfl⟩,fun h => (h hf).elim,fun _ => rfl⟩⟩
    change A.rank _ < A.rank x
    rw [rank,rank,ite_eq_left hf]
    split
    next ht => have := hs.2 ht; omega
    · have := height_le k (x+unit _ (A.dir x)); omega
  have hs : parent k n x ∉ box R (parent k n o) := fun h => hf ⟨hx,h⟩
  obtain ⟨⟨u,⟨w,hw⟩⟩,rfl⟩ := (point_bij (n := n) k).surjective x
  rw [parent_point u hw] at hs
  have hn : w ≠ 0 := by
    intro he
    refine hr ⟨u,hs,?_⟩
    change point k n u w = _
    simp [he,point,← Pi.zero_def]
  obtain ⟨v,hv,he,i,hz',hi⟩ := decrease (r u) hw hn
  have hy : point k n u v ∉ box R o := by
    intro ht
    have := parent_box o R ht
    rw [parent_point u hv] at this
    exact hs this
  have hg : ¬ fringe k R o (point k n u v) :=
    fun h => hs (by simpa only [parent_point u hv] using h.2)
  have hd : A.rank (point k n u v) < A.rank (point k n u w) := by
    rw [rank,rank,ite_eq_right hg,ite_eq_right hf,height,height,offset_at u hv,offset_at u hw]
    have hn' : 0 ≤ shell v := sum_nonneg fun _ _ => abs_nonneg _
    omega
  rcases hi with hi|hi
  · have hv' := (mem_tile.mp hv i).2
    rw [← hi,CellGauge.shift,ite_eq_left rfl] at hv'
    have hh : tip (point k n u w,i) = point k n u v := by rw [tip,← hi,point_step]
    have hm : (point k n u w,i) ∈ links R o :=
      mem_links.mpr ⟨hx,show tip _ ∉ box R o by rwa [hh]⟩
    exact ⟨⟨_,⟨_,hm⟩,hd,Or.inl ⟨rfl,hh⟩,
      fun _ => ⟨(marked_at r u hw i).mpr ⟨by omega,fun j hj => (hz' j hj).1⟩,rfl⟩,
      fun h => (hf h).elim⟩⟩
  · have hw' := (mem_tile.mp hw i).2
    rw [← hi,CellGauge.shift,ite_eq_left rfl] at hw'
    have hh : tip (point k n u v,i) = point k n u w := by rw [tip,← hi,point_step]
    have hm : (point k n u v,i) ∈ links R o :=
      mem_links.mpr ⟨hy,show tip _ ∉ box R o by rwa [hh]⟩
    exact ⟨⟨_,⟨_,hm⟩,hd,Or.inr ⟨rfl,hh⟩,
      fun _ => ⟨(marked_at r u hv i).mpr ⟨by omega,fun j hj => (hz' j hj).2⟩,
        (parent_point u hv).trans (parent_point u hw).symm⟩,fun h => (hf h).elim⟩⟩

def arrow (r : Box n → Rank) (x : Mobile k R o) := (A.pointer r x).some

def selected (r : Box n → Rank) (x : Mobile k R o) := (A.arrow r x).edge

theorem selected_injective (r : Box n → Rank) : Function.Injective (A.selected r) := by
  intro x y he
  let a := A.arrow r x
  let b := A.arrow r y
  have ha := a.sides
  change a.edge = b.edge at he
  rw [he] at ha
  have hx := a.lower
  have hy := b.lower
  rcases ha with ⟨hl,hr⟩|⟨hl,hr⟩ <;> rcases b.sides with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact Subtype.ext (hl.symm.trans hu)
  · rw [← hl,← hr] at hx
    rw [← hu,← hv] at hy
    exact (lt_asymm hx hy).elim
  · rw [← hl,← hr] at hx
    rw [← hu,← hv] at hy
    exact (lt_asymm hx hy).elim
  · exact Subtype.ext (hr.symm.trans hv)

variable {A} in
theorem Pointer.outside {x : Mobile k R o} (p : A.Pointer r x) :
    p.next ∉ box R o := by
  obtain ⟨hs,ht⟩ := mem_links.mp p.edge.property
  rcases p.sides with ⟨_,h⟩|⟨h,_⟩
  · rw [← h]; exact ht
  · rw [← h]; exact hs

theorem forest (r : Box n → Rank) (h : ∀ x, U (A.selected r x).val = 1) :
    Forest R (depth k R) k o U := by
  let S : Set (Box (dilate k n)) := {v | v ∉ box R o}
  have travel (x : Box (dilate k n)) (hx : x ∉ box R o) :
      ∃ u m, u ∉ box R (parent k n o) ∧ m ≤ A.rank x ∧ FixedPath S U m x (anchor k n u) := by
    induction hn : A.rank x using Nat.strong_induction_on generalizing x with
    | h d ih =>
      by_cases hr : retained k R o x
      · obtain ⟨u,hu,rfl⟩ := hr
        exact ⟨u,0,hu,Nat.zero_le _,.start hx⟩
      let v : Mobile k R o := ⟨x,hx,hr⟩
      let a := A.arrow r v
      have hl : A.rank a.next < d := a.lower.trans_eq hn
      obtain ⟨u,m,hu,hm,p⟩ := ih _ hl _ a.outside rfl
      refine ⟨u,m+1,hu,by omega,p.prepend hx ⟨a.edge.val.2,?_⟩⟩
      have he : U a.edge.val = 1 := h v
      rcases a.sides with ⟨hu,hv⟩|⟨hu,hv⟩
      · change a.edge.val.1 = x at hu
        exact Or.inl ⟨by rw [← hv,← hu]; rfl,by rw [← hu]; exact he⟩
      · change tip a.edge.val = x at hv
        exact Or.inr ⟨by rw [← hv,← hu]; rfl,by rw [← hu]; exact he⟩
  intro x hx
  obtain ⟨u,m,hu,hm,hp⟩ := travel x hx
  exact ⟨u,m,hu,hm.trans (A.rank_le x),hp⟩

private theorem regular {l : CellGauge.Edge (dilate k n)} (h : marked k r l) :
    parent k n (tip l) = parent k n l.1 := by
  obtain ⟨y,i⟩ := l
  obtain ⟨⟨u,⟨z,hz⟩⟩,rfl⟩ := (point_bij (n := n) k).surjective y
  have ht := (marked_at r u hz i).mp h
  simp only [tip,← point_step,parent_point u hz,parent_point u (CellGauge.in_tile hz ht.1)]

private theorem rank_child {l : CellGauge.Edge (dilate k n)} (h : marked k r l)
    (hu : parent k n l.1 ∉ box R (parent k n o)) :
    A.rank (CellGauge.prior k n l) < A.rank (CellGauge.child k n l) := by
  have ha : ¬ fringe k R o l.1 := fun hh => hu hh.2
  have hb : ¬ fringe k R o (tip l) := fun hh => hu ((regular h) ▸ hh.2)
  have hc := CellGauge.height_lower h
  unfold CellGauge.prior CellGauge.child at hc ⊢
  split at hc <;> rename_i hh <;> simpa only [hh,↓reduceIte,rank,ha,hb] using hc

/-- On every cell with surviving center the selected edges coincide
exactly with the original ranked tree. -/
theorem kept (r : Box n → Rank) (l : ↥(links R o)) (hu : parent k n l.val.1 ∉ box R (parent k n o)) :
    l ∈ Set.range (A.selected r) ↔ marked k r l.val := by
  constructor
  · rintro ⟨x,rfl⟩
    by_cases h : fringe k R o x
    · have he : (A.selected r x).val = (x.val,A.dir x) := (A.arrow r x).added h
      rw [he] at hu
      exact (hu h.2).elim
    · exact ((A.arrow r x).cell h).1
  intro hl
  let v := CellGauge.child k n l.val
  have hv : parent k n v = parent k n l.val.1 := by
    unfold v CellGauge.child
    split; exact regular hl; rfl
  have he : parent k n v ∉ box R (parent k n o) := by rwa [hv]
  have hs : v ∉ box R o := fun h => he (parent_box o R h)
  have hr : ¬ retained k R o v := by
    rintro ⟨u,_,h⟩
    have hh := CellGauge.index_iff (a := ⟨l.val,hl⟩) |>.mpr h
    rw [CellGauge.index_anchor] at hh
    contradiction
  let x : Mobile k R o := ⟨v,hs,hr⟩
  let a := A.arrow r x
  have ha := a.cell (fun h => he h.2)
  have hp : parent k n a.edge.val.1 ∉ box R (parent k n o) := by rw [ha.2]; exact he
  have hc := A.rank_child ha.1 hp
  have hd := a.lower
  have hx : CellGauge.child k n a.edge.val = x := by
    unfold CellGauge.child CellGauge.prior at hc
    unfold CellGauge.child
    split <;> rename_i ho
    · rw [ite_eq_left ho,ite_eq_left ho] at hc
      rcases a.sides with ⟨h₁,h₂⟩|⟨_,h₂⟩
      · rw [h₁,h₂] at hc; exact (lt_asymm hc hd).elim
      · exact h₂
    · rw [ite_eq_right ho,ite_eq_right ho] at hc
      rcases a.sides with ⟨h₁,_⟩|⟨h₁,h₂⟩
      · exact h₁
      · rw [h₁,h₂] at hc; exact (lt_asymm hc hd).elim
  have hh := CellGauge.child_inj (a := ⟨a.edge.val,ha.1⟩) (b := ⟨l.val,hl⟩) hx
  exact ⟨x,Subtype.ext (congrArg (fun p : CellGauge.Fixed k r => p.val) hh)⟩

end Attachment

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior.Cube
