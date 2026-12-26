import Mettapedia.QuantumTheory.YangMills.CenteredStarPaths
import Mettapedia.QuantumTheory.YangMills.CenteredInteriorDraw
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCenter

/-!
# Perturbing all links around an antipodal star

The centered path mean has Lipschitz constant one in the eight
outward star slots, before polar normalization. In the remaining
links the word length suffices. The two errors are kept separate
to retain the sharp linear amplification of the antipodal star.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths

open CenteredConnectors CenteredWords Exterior WilsonCenteredPaths CenteredTileBound
open WilsonPathDispersion (Letter Word back)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates SU2WilsonForwardNoise
open SU2WilsonAveragedCenter (minusOne quaternion_minusOne)
open CellGauge (gap_mul)

variable {n : Axis → ℕ} {k : ℕ} {u v t : ℝ}

theorem invert (a b : SU2) : gap a⁻¹ b⁻¹ = gap a b := by
  rw [← left a, mul_inv_cancel, ← right _ _ b, one_mul, mul_assoc,
    inv_mul_cancel,mul_one,CenteredTileBound.symm]

theorem read_diff {U V : Field (Box n) SU2} (h : ∀ l, gap (U l) (V l) ≤ u)
    (x : Box n) (a : Letter) :
    gap (CenteredWords.read (unit n) U x a) (CenteredWords.read (unit n) V x a) ≤ u := by
  unfold CenteredWords.read
  split
  · rw [invert]; exact h _
  · exact h _

theorem word_diff {U V : Field (Box n) SU2} (h : ∀ l, gap (U l) (V l) ≤ u)
    (x : Box n) (w : Word) :
    gap (run (unit n) U x w) (run (unit n) V x w) ≤ w.length * u := by
  induction w generalizing x with
  | nil => simp [run,gap]
  | cons a w ih =>
    rw [run,run,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm _ u]
    exact (gap_mul _ _ _ _).trans (add_le_add (read_diff h _ _) (ih _))

def span (k : ℕ) : ℝ := 10*k+1

theorem path_diff {U V : Field (Box n) SU2} (h : ∀ l, gap (U l) (V l) ≤ u)
    (hu : 0 ≤ u) (x : Box n) (a : Letter) {p : Choice} (hp : p ∈ paths k) :
    gap (path (unit n) k U x a p) (path (unit n) k V x a p) ≤ span k * u := by
  unfold path
  have hc := mul_le_mul_of_nonneg_right
    (show ((connector p).length:ℝ) ≤ 4*k by exact_mod_cast length_connector hp) hu
  refine (gap_mul _ _ _ _).trans ?_
  rw [invert]
  refine (add_le_add ((gap_mul _ _ _ _).trans
    (add_le_add (word_diff h _ _) (word_diff h _ _))) (word_diff h _ _)).trans ?_
  simp only [cross,List.length_replicate,span]
  push_cast
  linarith

theorem means {U V : Field (Box n) SU2} {x : Box n} {a : Letter}
    (h : ∀ p ∈ paths k,
      gap (path (unit n) k U x a p) (path (unit n) k V x a p) ≤ u) :
    ‖mean (unit n) k U x a - mean (unit n) k V x a‖ ≤ u := by
  have hp : (0:ℝ) < #(paths k) := by rw [paths_card]; positivity
  unfold mean WilsonCenteredPaths.average
  rw [← smul_sub,← sum_sub_distrib,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity),inv_mul_le_iff₀ hp]
  exact (norm_sum_le _ _).trans ((sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul]))

variable [∀ i, NeZero (n i)] {U V : Field (Box (dilate k n)) SU2}
variable (hn : ∀ i, 2 ≤ n i)
include hn

/-- Each ordered word reads a single outward value on fields supported
on the star. The index of that value is independent of the field. -/
theorem star_diff (hu : Agree {0} U 1) (hv : Agree {0} V 1)
    (h : ∀ l, gap (U l) (V l) ≤ v) (a : Letter) :
    ‖mean (unit _) k U 0 a - mean (unit _) k V 0 a‖ ≤ v := by
  apply means
  intro p hp
  have he := ordered_path hn hu hp a
  have hf := ordered_path hn hv hp a
  dsimp only at he hf
  split at he
  next hh =>
    rw [ite_eq_left hh] at hf
    rw [he,hf]
    exact read_diff h _ _
  next hh =>
    rw [ite_eq_right hh] at hf
    obtain ⟨b,hb,he⟩ := he
    obtain ⟨c,hc,hf⟩ := hf
    have hbc : b = c := slot_injective (card_le_one.mp (encounters_le_one first_ne p)
      (slot b) (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩)
      (slot c) (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2⟩))
    rw [he,hf,hbc]
    exact read_diff h _ _

abbrev Pattern := Axis → SU2

/-- All four positive directions can be chosen independently.
Inverting each incoming link gives the antipode of its partner. -/
def model (a : Pattern) (n : Axis → ℕ) : Field (Box n) SU2 := fun l =>
  if l.1 = 0 then a l.2 else if l.1 + unit n l.2 = 0 then (minusOne * a l.2)⁻¹ else 1

variable {b : Pattern}

omit hn [∀ i, NeZero (n i)] in
theorem supported : Agree {0} (model b n) 1 := by
  intro l hl
  have ha : l.1 ≠ 0 := (not_or.mp hl).1
  have hb : l.1 + unit n l.2 ≠ 0 := (not_or.mp hl).2
  simp [model,ha,hb]

omit [∀ i, NeZero (n i)] in
lemma unit_ne (i : Axis) : unit n i ≠ 0 := by
  have : NeZero (n i) := ⟨by have := hn i; omega⟩
  have : Fact (1 < n i) := ⟨hn i⟩
  intro he
  have hh := congrFun he i
  simp [unit] at hh

omit [∀ i, NeZero (n i)] in
lemma model_read (a : Letter) :
    CenteredWords.read (unit n) (model b n) 0 a = if a.2 then minusOne * b a.1 else b a.1 := by
  rcases a with ⟨i,_|_⟩ <;> simp [CenteredWords.read,model,unit_ne hn]

omit [∀ i, NeZero (n i)] in
lemma model_back (a : Letter) :
    heads (model b n) (slot (back a)) = -heads (model b n) (slot a) := by
  rw [heads_slot,heads_slot,model_read hn,model_read hn]
  rcases a with ⟨i,_|_⟩ <;> simp [back,quaternion_mul,quaternion_minusOne]

omit hn [∀ i, NeZero (n i)] in
def amp (k : ℕ) : ℝ := (2*(k:ℝ)+1)^3

omit hn [∀ i, NeZero (n i)] in
lemma amp_pos (k : ℕ) : 0 < amp k := by unfold amp; positivity

omit hn [∀ i, NeZero (n i)] in
structure Near (b : Pattern) (U : Field (Box n) SU2) (u v : ℝ) : Prop where
  outer : 0 ≤ u
  inner : 0 ≤ v
  outside : ∀ l, ¬ touches {0} l → gap (U l) 1 ≤ u
  inside : ∀ l, touches {0} l → gap (U l) (model b n l) ≤ v

omit hn in
theorem off (h : Near b U u v) (x : Box n) (i : Axis) (hl : ¬ touches {0} (x,i))
    {p : Choice} (hp : p ∈ paths k) :
    gap (path (unit _) k U (anchor k n x) (i,false) p) 1 ≤ span k * u := by
  let W : Field (Box (dilate k n)) SU2 := fun l => if touches {0} l then 1 else U l
  have hw : Agree {0} U W := fun l hl => (ite_eq_right hl).symm
  have hh (l) : gap (W l) 1 ≤ u := by
    unfold W
    split
    · simpa [gap] using h.outer
    next ht => exact h.outside l ht
  have hm : Set.MapsTo (parent k n) ({0} : Set _) {0} := by
    have hz : (0 : Site) ∈ tile k := mem_tile.mpr (by simp)
    rintro y (rfl : y = 0)
    have he : point k n 0 0 = 0 := by funext i; simp [point,anchor_zero]
    rw [← he, parent_point _ hz]; rfl
  rw [path_eq hm hw x i hl hp]
  exact path_bound hh h.outer _ _ hp

theorem on (h : Near b U u v) (a : Letter) :
    ‖mean (unit _) k U 0 a - (amp k)⁻¹ • quaternion (CenteredWords.read (unit n) (model b n) 0 a)‖
      ≤ span k * u + v := by
  let W : Field (Box (dilate k n)) SU2 := fun l => if touches {0} l then U l else 1
  have hw : Agree {0} W 1 := fun l hl => ite_eq_right hl
  have h₁ (l) : gap (U l) (W l) ≤ u := by
    unfold W
    split
    · simpa [gap] using h.outer
    next ht => exact h.outside l ht
  have h₂ (l) : gap (W l) (model b _ l) ≤ v := by
    unfold W
    split
    next ht => exact h.inside l ht
    next ht =>
      rw [supported (b := b) l ht]
      simpa [gap] using h.inner
  have hf (i) : 2 ≤ dilate k n i := (hn i).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hm := star_diff hn hw supported h₂ a
  rw [row_antipodal hn supported (model_back hf),model_read hf] at hm
  rw [model_read hn]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (mean (unit _) k W 0 a) _).trans
    (add_le_add (means fun _ hp => path_diff h₁ h.outer _ _ hp) hm)

theorem at_link (h : Near b U u v) (l : Box n × Axis) (hl : touches {0} l) :
    ‖(rectangle k n).center U l - (amp k)⁻¹ • quaternion (model b n l)‖ ≤ span k * u + v := by
  obtain ⟨x,i⟩ := l
  change x = 0 ∨ x + unit n i = 0 at hl
  rcases hl with rfl|hx
  · have hh := on hn h (i,false)
    change ‖mean (unit _) k U (anchor k n 0) (i,false) - _‖ ≤ _
    rw [anchor_zero]
    exact hh
  · have hx' : x = 0 - unit n i := eq_sub_iff_add_eq.mpr hx
    subst x
    have hh := on hn h (i,true)
    have he := (rectangle k n).reversed U 0 i
    change mean (unit _) k U (anchor k n 0) (i,true) =
      star ((rectangle k n).center U (0 - unit n i,i)) at he
    rw [anchor_zero] at he
    change ‖mean (unit _) k U 0 (i,true) -
      (amp k)⁻¹ • quaternion ((model b n (0 - unit n i,i))⁻¹)‖ ≤ _ at hh
    rwa [he,SU2WilsonAveragedLinearization.quaternion_inv_star,
      ← Quaternion.star_smul,← star_sub,norm_star] at hh

omit hn [∀ i, NeZero (n i)] in
theorem polar_cost {m : ℍ} {x y : SU2} {b δ : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ δ)
    (hl : δ < b) (he : ‖m-b • quaternion y‖ ≤ δ)
    (ht : 0 ≤ t) (hm : ‖m‖ ≤ 1) (hs : square m x ≤ t^2) :
    gap x y ≤ (δ+t)/(b-δ) := by
  have hh : b-δ ≤ ‖m‖ := by
    have := norm_le_norm_sub_add (b • quaternion y) m
    rw [norm_sub_rev,norm_smul,norm_quaternion,Real.norm_eq_abs,abs_of_nonneg hb] at this
    linarith
  rw [le_div_iff₀ (by linarith),mul_comm]
  exact (polar (norm_quaternion x) (norm_quaternion y) (sub_nonneg.mpr hl.le) hh
    (sub_le_self b hd)).trans ((norm_sub_le_norm_sub_add_norm_sub _ m _).trans
      ((add_le_add (error hm ht hs) he).trans_eq (add_comm _ _)))

omit hn [∀ i, NeZero (n i)] in
lemma span_pos (k : ℕ) : 0 < span k := by unfold span; positivity

variable {P : Set (Box n)} {X : Config n}

theorem update (h : Near b U u v) (hp : 0 ∈ P) (ho : Agree P X 1)
    (ht : 0 ≤ t) (hs : safe k (kept P)ᶜ t X U)
    (hl : span k*u + v < (amp k)⁻¹) :
    Near b X (2*span k*u+t) ((span k*u+v+t)/((amp k)⁻¹-(span k*u+v))) := by
  have h₁ := h.inner
  have h₂ := h.outer
  have h₃ := span_pos k
  have h₄ := sub_pos.mpr hl
  refine ⟨by positivity,by positivity,?_,?_⟩
  · intro l hh
    by_cases h' : touches P l
    · have he := hs l (mem_compl.mpr (fun hm => mem_kept.mp hm h'))
      have hx : noise (rectangle k n) U X l.1 l.2 ≤ t :=
        (Real.sqrt_le_iff).mpr ⟨ht,he⟩
      have hm := draw_bound (k := k) (U := U) (x := l.1) (i := l.2)
        X 1 (fun _ hw => off h _ _ hh hw)
      linarith
    rw [ho l h']
    simp only [Pi.one_apply,gap,sub_self,norm_zero]
    positivity
  intro l hh
  have he : touches P l := by
    rcases hh with h'|h'
    · exact Or.inl (by rw [show l.1 = 0 from h']; exact hp)
    · exact Or.inr (by rw [show l.1 + unit _ l.2 = 0 from h']; exact hp)
  exact polar_cost (inv_nonneg.mpr (amp_pos k).le) (by positivity) hl (at_link hn h _ hh) ht
    (norm_mean_le _ _ _ _ _) (hs l (mem_compl.mpr (fun hm => mem_kept.mp hm he)))

omit hn [∀ i, NeZero (n i)] in
theorem front_diff {U V : Config n} (h : ∀ l, gap (U l) (V l) ≤ t) (x : Box n) (i j : Axis) :
    front U x i j ≤ front V x i j + 4*t := by
  unfold front
  rw [← unit_rect,← unit_rect]
  simp only [rect,lengthVec,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,
    run,mul_one,CenteredWords.read,delta,Bool.false_eq_true,↓reduceIte]
  refine (triangle _ (V (x,i)*V (x+unit _ i,j)) _).trans ?_
  refine (add_le_add ((gap_mul _ _ _ _).trans (add_le_add (h _) (h _)))
    (triangle _ (V (x,j)*V (x+unit _ j,i)) _)).trans ?_
  rw [CenteredTileBound.symm (V (x,j)*_)]
  have he := (gap_mul (U (x,j)) (U (x+unit n j,i)) (V (x,j)) (V (x+unit n j,i))).trans
    (add_le_add (h _) (h _))
  linarith

/-- These six labelled chords recover the Gram matrix of the pattern. -/
def reading (b : Pattern) (i j : Axis) := gap (b i) (minusOne * b j)

omit [∀ i, NeZero (n i)] in
theorem model_front {i j : Axis} (hij : i ≠ j) :
    front (model b n) (-unit n j) i j = reading b i j := by
  have hh : -unit n j + unit n i ≠ 0 := by
    intro he
    apply unit_ne hn i
    funext l
    by_cases hl : l = i
    · subst l
      have := congrFun he i
      simpa [unit,hij] using this
    simp [unit,hl]
  have hf : -unit n j + unit n i + unit n j ≠ 0 := by
    rw [add_right_comm,neg_add_cancel,zero_add]; exact unit_ne hn i
  have hj : -unit n j ≠ 0 := neg_ne_zero.mpr (unit_ne hn j)
  unfold front
  rw [← unit_rect]
  simp only [rect,lengthVec,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,
    run,mul_one,CenteredWords.read,delta,Bool.false_eq_true,↓reduceIte]
  simp only [model,ite_eq_right hh,ite_eq_right hf,ite_eq_right hj,neg_add_cancel,ite_true,
    mul_one]
  rw [← left (minusOne * b j),mul_inv_cancel_left,mul_one,CenteredTileBound.symm]
  rfl

omit [∀ i, NeZero (n i)] in
theorem Near.visible {k : ℕ} (h : Near b X u v) (hw : v + 6*span k*u ≤ t)
    {i j : Axis} (hij : i ≠ j) :
    |front X (-unit n j) i j - reading b i j| ≤ 4*t := by
  have he : 1 ≤ span k := by unfold span; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hx (l) : gap (model b n l) (X l) ≤ t := by
    rw [CenteredTileBound.symm]
    have hu : u ≤ span k*u := le_mul_of_one_le_left h.outer he
    by_cases hl : touches {0} l
    · exact (h.inside l hl).trans (by linarith [h.outer])
    rw [supported (b := b) l hl]
    exact (h.outside l hl).trans (by linarith [h.outer,h.inner])
  have hy := front_diff hx (-unit n j) i j
  have hz := front_diff (fun l => (CenteredTileBound.symm _ _).trans_le (hx l)) (-unit n j) i j
  rw [model_front hn hij] at hy hz
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths
