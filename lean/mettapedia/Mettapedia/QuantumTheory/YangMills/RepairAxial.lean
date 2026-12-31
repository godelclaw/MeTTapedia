import Mettapedia.QuantumTheory.YangMills.RepairPrediction

/-!
# Chord control on a periodic patch

Choose one axial frame on a lifted box including every tested path.
The frame is a genuine periodic gauge. The uniform chord estimate
requires no bound on its values outside the box. In this frame an
original face bound controls the lengths of both connectors and the
crossing, including reads at translated sites and inverse links.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme.Action

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open WilsonPathDispersion (Letter Word)
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas
open CoverBox (box)

variable {n : Axis → ℕ} {r k : ℕ} {o : Box n} {U : Field (Box n) SU2} {d : ℝ}

/-- The extra site is needed at the tip of a positive link. -/
theorem torus_axial (hn : ∀ i, 2*(r+1) < n i) (hd : 0 ≤ d)
    (hu : ∀ x ∈ box (r+1) o, ∀ i j, front U x i j ≤ d) :
    ∃ g : Box n → SU2, ∀ x ∈ box r o, ∀ i,
      gap (gauge (unit n) g U (x,i)) 1 ≤ 8*((r:ℝ)+1)*d := by
  let m := r+1
  let h := axial (-(top m)) (readBox o U)
  have hc : Control gap (readBox o U) (block m) d := by
    intro x i j hx _ _ _
    have hh := hu (shift o x) (box_eq.mpr ⟨x,hx,rfl⟩) i j
    rw [front,← unit_rect] at hh
    simpa [rect,run,CenteredWords.read,delta,lengthVec,readBox,shift_step] using hh
  have ha := PuncturedGauge.rectangle chord hc hd (width m)
  let g (x : Box n) := if he : x ∈ box m o then h (box_eq.mp he).choose else 1
  have hg (x : Site) (hx : x ∈ block m) : g (shift o x) = h x := by
    have he : shift o x ∈ box m o := box_eq.mpr ⟨x,hx,rfl⟩
    rw [show g (shift o x) = _ from dite_eq_left he]
    exact congrArg h (shift_inj hn o (box_eq.mp he).choose_spec.1 hx (box_eq.mp he).choose_spec.2)
  refine ⟨g,fun x hx i => ?_⟩
  obtain ⟨z,hz,rfl⟩ := box_eq.mp hx
  have hm := block_mono (Nat.le_succ _) hz
  have hh : z + basis i ∈ block m := by
    refine mem_block.mpr fun j => ?_
    have := abs_le.mp (mem_block.mp hz j)
    rw [add_at,abs_le]
    unfold m
    split <;> omega
  have hw := ha.gauged chord hm hh
  change gap (h z * U (shift o z,i) * (h (z + basis i))⁻¹) 1 ≤ _ at hw
  change gap (g (shift o z) * U (shift o z,i) * (g (shift o z + unit n i))⁻¹) 1 ≤ _
  rw [← shift_step,hg _ hm,hg _ hh]
  simpa only [m,Nat.cast_succ] using hw

theorem length_bound (x : Box n) (w : Word)
    (h : ∀ y ∈ box w.length x, ∀ i, gap (U (y,i)) 1 ≤ d) :
    length (unit n) U x w ≤ w.length * d := by
  induction w generalizing x with
  | nil => simp [length]
  | cons a w ih =>
    have ha : x + delta (unit n) a ∈ box 1 x :=
      nearby ⟨[a],le_rfl,by simp [lengthVec]⟩
    have hb := ih _ fun y hy =>
      h y (CoverBox.mono (by simp [Nat.add_comm]) _ (CoverBox.add ha hy))
    have hh : gap (CenteredWords.read (unit n) U x a) 1 ≤ d := by
      unfold CenteredWords.read
      split
      · rename_i he
        simp only [delta,he,ite_eq_left,← sub_eq_add_neg] at ha
        rw [SU2CenteredBlock.CellGauge.gap_inv]
        exact h _ (CoverBox.mono (by simp) _ ha) _
      · exact h _ (CoverBox.center ..) _
    rw [length,List.length_cons,Nat.cast_succ]
    linarith only [hh,hb]

theorem path_bound (hd : 0 ≤ d) (x : Box n) (a : Letter)
    (h : ∀ y ∈ box (patchRadius k) x, ∀ i, gap (U (y,i)) 1 ≤ d)
    {p : Choice} (hp : p ∈ paths k) :
    costPath (unit n) k U x a p ≤ (10*(k:ℝ)+1)*d := by
  have hh := length_connector hp
  have hl : x + lengthVec (unit n) (connector p) ∈ box (4*k) x :=
    nearby ⟨_,hh,rfl⟩
  have hr : x + vector (unit n) k a ∈ box (2*k+1) x :=
    nearby ⟨cross k a,by simp [cross],by simp [lengthVec,cross,vector]⟩
  have he := length_bound x (connector p) (fun y hy =>
    h y (CoverBox.mono (by unfold patchRadius; omega) _ hy))
  have hf := length_bound _ (cross k a) (fun y hy =>
    h y (CoverBox.mono (by simp only [patchRadius,cross,List.length_replicate]; omega) _
      (CoverBox.add hl hy)))
  have ht := length_bound _ (connector p) (fun y hy =>
    h y (CoverBox.mono (by unfold patchRadius; omega) _ (CoverBox.add hr hy)))
  have hm : ((connector p).length:ℝ) ≤ 4*k := by exact_mod_cast hh
  simp only [cross,List.length_replicate,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hf
  unfold costPath cross
  linarith only [he,hf,ht,mul_le_mul_of_nonneg_right hm hd]

open SU2WilsonAveragedKernel (pairing_frame)
open SU2WilsonForwardNoise (square)

variable [∀ i, NeZero (n i)] (S : Scheme k) {A : Box n → Bool}

def firstCost (S : Scheme k) (r : ℕ) :=
  3*(10*(k:ℝ)+1)*(8*((r:ℝ)+1)) + 4/S.T.θ

/-- One frame works for every crossing whose possible witnesses
fit in the box. Its cost involves the original face bound d and
the actual draw in the original frame. -/
theorem axial_prediction (choice : Test.Draw n) (hp : S.T.prob U A ≠ 0)
    (hn : ∀ i, 2*(r+1) < n i) (hd : 0 ≤ d)
    (hu : ∀ x ∈ box (r+1) o, ∀ i j, front U x i j ≤ d) :
    ∃ g : Box n → SU2, ∀ x, box (witnessRadius S) x ⊆ box r o → ∀ (l : Letter) (v : SU2),
      let G := gauge (unit n) g U
      let F := S.replaced choice A U
      let q := mean (unit n) k (gauge (unit n) g F) x l
      let w := g x * v * (g (x+vector (unit n) k l))⁻¹
      let B := draw (mean (unit n) k F x l) v + firstCost S r * d
      gap w 1 ≤ B ∧
        Sample B (force q w)
          ((2:ℝ) • (SU2WilsonCoordinates.vector w - addMean (unit n) k (links G) x l)) := by
  obtain ⟨g,hg⟩ := torus_axial hn hd hu
  refine ⟨g,fun x hx l v => ?_⟩
  let G := gauge (unit n) g U
  let F := S.replaced choice A U
  let w := g x * v * (g (x+vector (unit n) k l))⁻¹
  let q := mean (unit n) k (gauge (unit n) g F) x l
  let D := (10*(k:ℝ)+1)*(8*((r:ℝ)+1)*d)
  have he : draw q w = draw (mean (unit n) k F x l) v := by
    unfold q w draw square
    rw [mean_gauge,pairing_frame,LinearIsometryEquiv.norm_map]
  have hw : 2 ≤ 4*d/S.T.θ ∨ q = mean (unit n) k G x l := by
    by_cases hm : mean (unit n) k F x l = mean (unit n) k U x l
    · right
      unfold q G
      rw [mean_gauge,mean_gauge,hm]
    obtain ⟨y,hy,i,j,h⟩ := changed_witness S choice hp x l hm
    have hh := hu _ (CoverBox.mono (Nat.le_succ _) o (hx hy)) i j
    exact Or.inl ((le_div_iff₀ S.T.θ_pos).mpr (by linarith only [h,hh]))
  have hpath (p) (hp : p ∈ paths k) : costPath (unit n) k G x l p ≤ D := by
    exact path_bound (by positivity) x l (fun y hy =>
      hg y (hx (CoverBox.mono (by unfold witnessRadius; omega) _ hy))) hp
  have ht := S.T.θ_pos
  have hh := changed_draw (unit n) k G w (norm_mean_le _ _ _ _ _)
    (by positivity) (show 0 ≤ D by unfold D; positivity) hpath hw
  dsimp only at hh ⊢
  rw [he,show draw (mean (unit n) k F x l) v + 3*D + 4*d/S.T.θ =
    draw (mean (unit n) k F x l) v + firstCost S r * d by unfold D firstCost; ring] at hh
  exact hh

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme.Action
