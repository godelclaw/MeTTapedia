import Mettapedia.QuantumTheory.YangMills.CenteredCellEnergy
import Mettapedia.ProbabilityTheory.GaugeIntegration

/-!
# The forest of centered cell gauges

Inside each tile an arbitrary ordering of the four axes gives a
coordinate tree. Its links may point either towards or away from
the anchor. The other links include every seam, without identifications
even for periods of length one on the coarse torus.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge

open CenteredConnectors CenteredWords CenteredTileBound
open Mettapedia.ProbabilityTheory.GaugeIntegration

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k : ℕ}

abbrev Edge (n : Axis → ℕ) := Box n × Axis

def offset (k : ℕ) (n : Axis → ℕ) [∀ i, NeZero (n i)]
    (y : Box (dilate k n)) : Site := (splitCell k n y).2

def marked (k : ℕ) (r : Box n → Rank) (l : Edge (dilate k n)) : Prop :=
  let p := splitCell k n l.1
  p.2.val l.2 < k ∧ ∀ j, r p.1 l.2 < r p.1 j → p.2.val j = 0

def tip (l : Edge n) : Box n := l.1 + unit n l.2

def outward (k : ℕ) (n : Axis → ℕ) [∀ i, NeZero (n i)] (l : Edge (dilate k n)) : Prop :=
  0 ≤ offset k n l.1 l.2

def child (k : ℕ) (n : Axis → ℕ) [∀ i, NeZero (n i)] (l : Edge (dilate k n)) :=
  if outward k n l then tip l else l.1

def prior (k : ℕ) (n : Axis → ℕ) [∀ i, NeZero (n i)] (l : Edge (dilate k n)) :=
  if outward k n l then l.1 else tip l

def height (k : ℕ) (n : Axis → ℕ) [∀ i, NeZero (n i)] (y : Box (dilate k n)) :=
  (shell (offset k n y)).toNat

theorem marked_at (r : Box n → Rank) (x : Box n) {z : Site} (hz : z ∈ tile k)
    (i : Axis) :
    marked k r (point k n x z,i) ↔
      z i < k ∧ ∀ j, r x i < r x j → z j = 0 := by
  simp only [marked,split_point x hz]

theorem offset_at (x : Box n) {z : Site} (hz : z ∈ tile k) :
    offset k n (point k n x z) = z := by simp only [offset,split_point x hz]

theorem shell_step (z : Site) (i : Axis) :
    shell (z + basis i) = shell z - |z i| + |z i + 1| := by
  rw [shell,shell,← sum_erase_add _ _ (mem_univ i),
    ← sum_erase_add _ (fun j => |z j|) (mem_univ i)]
  rw [sum_congr (s₂ := univ.erase i) (g := fun j => |z j|) rfl
    (fun j hj => by simp [basis,(mem_erase.mp hj).1]),shift,ite_eq_left rfl]
  ring

variable {r : Box n → Rank} {l : Edge (dilate k n)}

theorem height_lower (h : marked k r l) :
    height k n (prior k n l) < height k n (child k n l) := by
  obtain ⟨y,i⟩ := l
  obtain ⟨⟨x,⟨z,hz⟩⟩,rfl⟩ := (point_bij (n := n) k).surjective y
  obtain ⟨hi,_⟩ := (marked_at r x hz i).mp h
  have hn : 0 ≤ shell z := sum_nonneg fun _ _ => abs_nonneg _
  simp only [prior,child,outward,offset_at x hz,tip,← point_step]
  split <;> rw [height,height,offset_at x hz,offset_at x (in_tile hz hi),shell_step]
  · rw [abs_of_nonneg (by omega : 0 ≤ z i),abs_of_nonneg (by omega : 0 ≤ z i + 1)]
    omega
  · have hn' : 0 ≤ shell (z + basis i) := sum_nonneg fun _ _ => abs_nonneg _
    rw [shell_step] at hn'
    simp only [abs_of_nonpos (by omega : z i ≤ 0),abs_of_nonpos (by omega : z i+1 ≤ 0)] at hn' ⊢
    omega

/-- At the higher endpoint the direction is forced by the last
nonzero coordinate and the orientation by its sign. -/
theorem child_data (h : marked k r l) :
    let p := splitCell k n (child k n l)
    p.2.val l.2 ≠ 0 ∧ (∀ j, r p.1 l.2 < r p.1 j → p.2.val j = 0) ∧
      (outward k n l ↔ 0 < p.2.val l.2) := by
  obtain ⟨y,i⟩ := l
  obtain ⟨⟨x,⟨z,hz⟩⟩,rfl⟩ := (point_bij (n := n) k).surjective y
  obtain ⟨hi,hl⟩ := (marked_at r x hz i).mp h
  change _ ∧ _ ∧ _
  simp only [child,outward,offset_at x hz,tip,← point_step]
  split
  · simp only [split_point x (in_tile hz hi),shift,ite_true]
    refine ⟨by omega,?_,by omega⟩
    intro j hj
    rw [hl j hj,ite_eq_right (by rintro rfl; exact lt_irrefl _ hj),add_zero]
  · simp only [split_point x hz]
    exact ⟨by omega,hl,by omega⟩

abbrev Fixed (k : ℕ) (r : Box n → Rank) := {l // marked k r l}
abbrev Free (k : ℕ) (r : Box n → Rank) := {l // ¬ marked k r l}

theorem child_inj {a b : Fixed k r} (h : child k n a.val = child k n b.val) :
    a = b := by
  have ha := child_data a.property
  have hb := child_data b.property
  dsimp only at ha hb
  rw [h] at ha
  have hi : a.val.2 = b.val.2 := by
    let s := r (splitCell k n (child k n b.val)).1
    rcases lt_trichotomy (s a.val.2) (s b.val.2) with hl | he | hg
    · exact (hb.1 (ha.2.1 _ hl)).elim
    · exact s.injective he
    · exact (ha.1 (hb.2.1 _ hg)).elim
  have hout : outward k n a.val ↔ outward k n b.val := by rw [ha.2.2,hi,hb.2.2]
  apply Subtype.ext
  refine Prod.ext ?_ hi
  by_cases hs : outward k n b.val
  · simp only [child,ite_eq_left (hout.mpr hs),ite_eq_left hs,tip,hi] at h
    exact add_right_cancel h
  · simpa only [child,ite_eq_right (mt hout.mp hs),ite_eq_right hs] using h


def index (k : ℕ) (r : Box n → Rank) (y : Box (dilate k n)) : Option (Fixed k r) :=
  if h : ∃ a : Fixed k r, child k n a.val = y then some h.choose else none

theorem index_iff {a : Fixed k r} {y : Box (dilate k n)} :
    index k r y = some a ↔ child k n a.val = y := by
  unfold index
  split
  · next h =>
      rw [Option.some.injEq]
      exact ⟨fun he => he ▸ h.choose_spec, fun he => child_inj (h.choose_spec.trans he.symm)⟩
  · next h =>
      exact iff_of_false (by simp) (fun he => h ⟨a,he⟩)

theorem index_anchor (k : ℕ) (r : Box n → Rank) (x : Box n) :
    index k r (anchor k n x) = none := by
  cases h : index k r (anchor k n x) with
  | none => rfl
  | some a =>
    have hd := (child_data a.property).1
    have hz : (0 : Site) ∈ tile k := mem_tile.mpr (by simp)
    have he : point k n x 0 = anchor k n x := by ext; simp [point]
    rw [index_iff.mp h,← he,split_point x hz] at hd
    exact (hd rfl).elim

def ends (k : ℕ) (r : Box n → Rank) : Ends (Edge (dilate k n)) (Fixed k r) :=
  ⟨fun l => index k r l.1,fun l => index k r (tip l)⟩

def forest (k : ℕ) (r : Box n → Rank) : Forest (ends k r) (Free k r) where
  edge := Equiv.sumCompl (marked k r)
  rank a := height k n (child k n a.val)
  up a := index k r (prior k n a.val)
  lower := by
    intro a b h
    rw [index_iff.mp h]
    exact height_lower a.property
  sides := by
    intro a
    change (index k r a.val.1 = some a ∧ index k r (tip a.val) = index k r (prior k n a.val)) ∨
      (index k r a.val.1 = index k r (prior k n a.val) ∧ index k r (tip a.val) = some a)
    by_cases h : outward k n a.val
    · exact Or.inr ⟨by rw [prior,ite_eq_left h],index_iff.mpr (by rw [child,ite_eq_left h])⟩
    · exact Or.inl ⟨index_iff.mpr (by rw [child,ite_eq_right h]),by rw [prior,ite_eq_right h]⟩

theorem rooted_fix (k : ℕ) (r : Box n → Rank) (y : Free k r → SU2WilsonBlockPilot.SU2) :
    Rooted k r ((forest k r).fix y) := by
  intro x z hz i hi hl
  exact (forest k r).fix_marked y ⟨(point k n x z,i), (marked_at r x hz i).mpr ⟨hi,hl⟩⟩

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge
