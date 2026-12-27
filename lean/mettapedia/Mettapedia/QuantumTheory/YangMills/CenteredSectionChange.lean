import Mettapedia.QuantumTheory.YangMills.CenteredCellIntegral
import Mettapedia.ProbabilityTheory.GaugeSection

/-!
# Changing the gauge tree in a centered integration

A new coordinate ordering can be chosen independently in every
centered cell. The section change on the free links is local and
preserves the full generated weight at fixed retained field. A change
of frame on the retained field also lifts to a section change, acting
on all finer layers through their anchors.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge

open CenteredConnectors CenteredWords CenteredTileBound Exterior
open SU2WilsonBlockPilot (SU2)
open Mettapedia.ProbabilityTheory.GaugeIntegration

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k : ℕ} {r t : Box n → Rank}

/-- Equations along the selected tree in one cell. -/
def Follows (k : ℕ) {n : Axis → ℕ} [∀ i, NeZero (n i)] (x : Box n) (p : Rank)
    (U : Field (Box (dilate k n)) SU2) (f : Box (dilate k n) → SU2) : Prop :=
  ∀ z, z ∈ tile k → ∀ i, z i < (k:ℤ) → (∀ j, p i < p j → z j = 0) →
    f (point k n x (z + basis i)) = f (point k n x z) * U (point k n x z,i)

variable {x : Box n} {p : Rank} {U W : Field (Box (dilate k n)) SU2}
  {f h : Box (dilate k n) → SU2}

theorem follows_of_rooted (hU : Rooted k r (gauge (unit _) f U)) (x : Box n) :
    Follows k x (r x) U f := by
  intro z hz i hi hl
  rw [point_step]
  exact ((mul_inv_eq_one.mp (hU x z hz i hi hl))).symm

/-- A path length bound, in the bi-invariant quaternion chord.
The initial relative rotation at the anchor need not be the identity. -/
theorem Follows.distortion (hf : Follows k x p U f) (hh : Follows k x p W h)
    {d : ℝ} (hd : 0 ≤ d)
    (hc : ∀ z, z ∈ tile k → ∀ i, z i < (k:ℤ) → (∀ j, p i < p j → z j = 0) →
      gap (U (point k n x z,i)) (W (point k n x z,i)) ≤ d)
    {y : Box (dilate k n)} (hy : parent k n y = x) :
    gap (f y * (h y)⁻¹) (f (anchor k n x) * (h (anchor k n x))⁻¹) ≤ 4 * (k:ℝ) * d := by
  obtain ⟨⟨a,⟨w,hw⟩⟩,rfl⟩ := (point_bij (n := n) k).surjective y
  rw [parent_point a hw] at hy
  subst a
  refine travel p (fun _ => True) (fun _ => True)
    (fun z => f (point k n x z) * (h (point k n x z))⁻¹) _ hd
    (by intros; trivial) ?_ ?_ hw trivial
  · intro z _ _ ho
    have hz : z = 0 := funext fun i => ho i trivial
    have hp : point k n x 0 = anchor k n x := by ext; simp [point]
    rw [hz,hp]
  · intro z i hz _ _ hi hl
    have ha := fun j => hl j trivial
    rw [hf z hz i hi ha,hh z hz i hi ha, mul_inv_rev, ← mul_assoc, right, mul_assoc]
    conv_lhs => lhs; rw [← mul_one (f (point k n x z))]
    rw [left]
    rw [← right _ _ (W (point k n x z,i)),one_mul,inv_mul_cancel_right,symm]
    exact hc z hz i hi ha

theorem Follows.rigid (hf : Follows k x p U f) (hh : Follows k x p U h)
    {y : Box (dilate k n)} (hy : parent k n y = x) :
    f y * (h y)⁻¹ = f (anchor k n x) * (h (anchor k n x))⁻¹ := by
  have he := hf.distortion hh (d := 0) le_rfl (by intros; simp [gap]) hy
  rw [mul_zero,gap] at he
  exact SU2WilsonCoordinates.quaternion_injective
    (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _))))

/-- Frame making all selected tree links equal to the identity. -/
def frame (k : ℕ) (r : Box n → Rank) (U : Field (Box (dilate k n)) SU2)
    (y : Box (dilate k n)) : SU2 := site ((forest k r).turn U) (index k r y)

@[simp] theorem frame_anchor (k : ℕ) (r : Box n → Rank)
    (U : Field (Box (dilate k n)) SU2) (x : Box n) :
    frame k r U (anchor k n x) = 1 := by rw [frame,index_anchor]; rfl

theorem section_eq (k : ℕ) (r : Box n → Rank) (U : Field (Box (dilate k n)) SU2) :
    (forest k r).fix ((forest k r).coordinates U) = gauge (unit _) (frame k r U) U :=
  (forest k r).reconstruct U

theorem follows_frame (k : ℕ) (r : Box n → Rank) (U : Field (Box (dilate k n)) SU2)
    (x : Box n) : Follows k x (r x) U (frame k r U) :=
  follows_of_rooted (by rw [← section_eq]; exact rooted_fix k r _) x

omit [∀ i, NeZero (n i)] in
theorem gauge_compose (g h : Box n → SU2) (V : Field (Box n) SU2) :
    gauge (unit n) g (gauge (unit n) h V) = gauge (unit n) (g*h) V := by
  funext l
  simp [CenteredWords.gauge,mul_assoc]

theorem frame_gauge (k : ℕ) (r : Box n → Rank) (U : Field (Box (dilate k n)) SU2)
    (g : Box (dilate k n) → SU2) (y : Box (dilate k n)) :
    frame k r (gauge (unit _) g U) y * g y =
      g (anchor k n (parent k n y)) * frame k r U y := by
  let V := gauge (unit _) g U
  have hf : Follows k (parent k n y) (r (parent k n y)) U (frame k r V * g) := by
    apply follows_of_rooted
    unfold V
    rw [← gauge_compose,← section_eq]
    exact rooted_fix k r _
  have he := hf.rigid (follows_frame k r U _) (y := y) rfl
  simp only [Pi.mul_apply,frame_anchor,one_mul,inv_one,mul_one] at he
  exact mul_inv_eq_iff_eq_mul.mp he

theorem coordinates_gauge (k : ℕ) (r : Box n → Rank) (U : Field (Box (dilate k n)) SU2)
    (g : Box (dilate k n) → SU2) (hg : ∀ x, g (anchor k n x) = 1) :
    (forest k r).coordinates (gauge (unit _) g U) = (forest k r).coordinates U := by
  have hm : frame k r (gauge (unit _) g U) * g = frame k r U := by
    funext y
    rw [Pi.mul_apply,frame_gauge,hg,one_mul]
  have he := section_eq k r (gauge (unit _) g U)
  rw [gauge_compose,hm,← section_eq] at he
  funext j
  simpa only [Forest.fix_free] using congrFun he ((forest k r).edge (.inr j))

/-- The compensating gauge vanishes outside the cells whose tree changed. -/
theorem frame_away (k : ℕ) (r t : Box n → Rank) (y : Free k r → SU2)
    {z : Box (dilate k n)} (hz : r (parent k n z) = t (parent k n z)) :
    frame k t ((forest k r).fix y) z = 1 := by
  have ha : Follows k (parent k n z) (t (parent k n z)) ((forest k r).fix y) 1 := by
    rw [← hz]
    have hg : gauge (unit _) (1 : Box (dilate k n) → SU2) ((forest k r).fix y) = (forest k r).fix y := by
      funext l; simp [CenteredWords.gauge]
    exact follows_of_rooted (by rw [hg]; exact rooted_fix k r y) _
  simpa using (follows_frame k t ((forest k r).fix y) _).rigid ha (y := z) rfl

/-- Re-express a configuration in a different section. -/
def retag (k : ℕ) (r t : Box n → Rank) (y : Free k r → SU2) : Free k t → SU2 :=
  (forest k t).coordinates ((forest k r).fix y)

theorem retag_comp (k : ℕ) (r t u : Box n → Rank) (y : Free k r → SU2) :
    retag k t u (retag k r t y) = retag k r u y := by
  unfold retag
  rw [section_eq,coordinates_gauge _ _ _ _ (frame_anchor _ _ _)]

theorem retag_self (k : ℕ) (r : Box n → Rank) (y : Free k r → SU2) :
    retag k r r y = y := by
  have he := section_eq k r ((forest k r).fix y)
  have hf : frame k r ((forest k r).fix y) = 1 := funext fun _ => frame_away k r r y rfl
  rw [hf] at he
  funext j
  apply Eq.trans ((forest k r).fix_free _ j).symm
  unfold retag
  rw [he]
  simp [CenteredWords.gauge]

theorem retag_away (k : ℕ) (r t : Box n → Rank) (y : Free k r → SU2)
    (l : Edge (dilate k n)) (ha : r (parent k n l.1) = t (parent k n l.1))
    (hb : r (parent k n (tip l)) = t (parent k n (tip l))) :
    (forest k t).fix (retag k r t y) l = (forest k r).fix y l := by
  rw [retag,section_eq]
  change frame k t _ l.1 * _ * (frame k t _ (tip l))⁻¹ = _
  rw [frame_away k r t y ha,frame_away k r t y hb,inv_one,one_mul,mul_one]

attribute [local instance] instIsInvInvariantSubtypeMatrixFinOfNatNatComplexMemSubmonoidSU2Volume

/-- Haar integrated over a complete forest, followed by projection to another. -/
theorem projection (k : ℕ) (r t : Box n → Rank) :
    Measure.map (forest k t).coordinates (volume : Measure (Field (Box (dilate k n)) SU2)) =
      Measure.map (retag k r t) volume := by
  let μ : Measure (Fixed k r → SU2) := volume
  let ν : Measure (Free k r → SU2) := volume
  let A (p : (Fixed k r → SU2) × (Free k r → SU2)) :=
    (ends k r).act p.1 ((forest k r).fix p.2)
  have hp : MeasurePreserving A (μ.prod ν) volume := by
    unfold μ ν
    rw [volume_pi,volume_pi,volume_pi]
    exact (forest k r).chart volume
  have he : (forest k t).coordinates ∘ A = retag k r t ∘ Prod.snd := by
    funext p
    let g (z) := site p.1 (index k r z)
    have he : A p = gauge (unit _) g ((forest k r).fix p.2) := rfl
    simp only [Function.comp_apply,he,retag]
    exact coordinates_gauge k t ((forest k r).fix p.2) g
      (fun x => by unfold g; rw [index_anchor]; rfl)
  have hm : Measurable (retag k r t) :=
    (forest k t).measurable_coordinates.comp (forest k r).measurable_fix
  rw [← hp.map_eq,Measure.map_map (forest k t).measurable_coordinates hp.measurable,he,
    ← Measure.map_map hm measurable_snd,(measurePreserving_snd (μ := μ) (ν := ν)).map_eq]

theorem preserving_retag (k : ℕ) (r t : Box n → Rank) :
    MeasurePreserving (retag k r t) volume volume := by
  refine ⟨(forest k t).measurable_coordinates.comp (forest k r).measurable_fix, ?_⟩
  rw [← projection k r t, projection k t t, show retag k t t = id from funext (retag_self k t),
    Measure.map_id]

theorem parent_anchor (k : ℕ) (n : Axis → ℕ) [∀ i, NeZero (n i)] (x : Box n) :
    parent k n (anchor k n x) = x := by
  have he : point k n x 0 = anchor k n x := by ext; simp [point]
  rw [← he]
  exact parent_point x (mem_tile.mpr (by simp))

/-- The compensating rotation has the prescribed output frame on the
anchor sites. -/
def compensate (k : ℕ) (r t : Box n → Rank) (g : Box n → SU2) (y : Free k r → SU2) :
    Box (dilate k n) → SU2 :=
  (g ∘ parent k n) * frame k t ((forest k r).fix y)

theorem compensate_anchor (k : ℕ) (r t : Box n → Rank) (g : Box n → SU2)
    (y : Free k r → SU2) :
    compensate k r t g y ∘ (rectangle k n).anchor = g := by
  funext x
  change g (parent k n (anchor k n x)) * frame k t _ (anchor k n x) = _
  rw [frame_anchor,parent_anchor,mul_one]

/-- Joint change of coarse frame and local coordinates. -/
def change (k : ℕ) (r t : Box n → Rank) (g : Box n → SU2) (y : Free k r → SU2) :
    Free k t → SU2 :=
  fun l => g (parent k n l.val.1) * retag k r t y l * (g (parent k n (tip l.val)))⁻¹

theorem preserving_change (k : ℕ) (r t : Box n → Rank) (g : Box n → SU2) :
    MeasurePreserving (change k r t g) volume volume := by
  let A (w : Free k t → SU2) (l : Free k t) :=
    g (parent k n l.val.1) * w l * (g (parent k n (tip l.val)))⁻¹
  have hA : MeasurePreserving A volume volume :=
    measurePreserving_pi (fun _ => (volume : Measure SU2)) (fun _ => volume)
      (fun l => (measurePreserving_mul_right volume _).comp (measurePreserving_mul_left volume _))
  exact hA.comp (preserving_retag k r t)

theorem change_field (k : ℕ) (r t : Box n → Rank) (g : Box n → SU2)
    (y : Free k r → SU2) :
    (forest k t).fix (change k r t g y) =
      gauge (unit _) (compensate k r t g y) ((forest k r).fix y) := by
  let U := (forest k r).fix y
  let a := g ∘ parent k n
  have hm : frame k t (gauge (unit _) a U) * a = compensate k r t g y := by
    funext z
    rw [Pi.mul_apply,frame_gauge]
    simp only [compensate,Pi.mul_apply,a,Function.comp_apply,parent_anchor,U]
  have he := section_eq k t (gauge (unit _) a U)
  rw [gauge_compose,hm] at he
  suffices hh : change k r t g y = (forest k t).coordinates (gauge (unit _) a U) by
    rw [hh]
    exact he
  unfold U at he
  rw [compensate,← gauge_compose,← section_eq] at he
  funext l
  have hl := congrFun he ((forest k t).edge (.inr l))
  rw [Forest.fix_free] at hl
  change _ = g (parent k n l.val.1) * (forest k t).fix (retag k r t y)
    ((forest k t).edge (.inr l)) * (g (parent k n (tip l.val)))⁻¹ at hl
  rw [Forest.fix_free] at hl
  exact hl.symm

theorem density_change (k : ℕ) (r t : Box n → Rank) (g : Box n → SU2)
    (y : Free k r → SU2) (s : ℝ) (V : Field (Box n) SU2) :
    (rectangle k n).density s (gauge (unit _) g V,(forest k t).fix (change k r t g y)) =
    (rectangle k n).density s (V,(forest k r).fix y) := by
  rw [change_field]
  have he := (rectangle k n).density_gauge s (compensate k r t g y) ((forest k r).fix y) V
  rw [compensate_anchor] at he
  exact he

/-- The same coordinate change works on the true conditional densities
after every preceding schedule, including their normalizations. -/
theorem conditional_change (k : ℕ) (r t : Box n → Rank) (g : Box n → SU2)
    (y : Free k r → SU2) (β s : ℝ) (q : Schedule) (V : Field (Box n) SU2) :
    let U := (forest k r).fix y
    let W := (forest k t).fix (change k r t g y)
    let X := gauge (unit _) g V
    evolve β (dilate k n) q W * (rectangle k n).density s (X,W) /
      evolve β n ((k,s)::q) X =
    evolve β (dilate k n) q U * (rectangle k n).density s (V,U) /
      evolve β n ((k,s)::q) V := by
  dsimp only
  rw [density_change,evolve_gauge,change_field,evolve_gauge]

/-- At each layer the induced frame is the inherited rotation,
up to the product along one tree path in the current cell. -/
theorem compensate_gap (k : ℕ) (r t : Box n → Rank) (g h : Box n → SU2)
    (y w : Free k r → SU2) {d : ℝ} (hd : 0 ≤ d)
    (hc : ∀ l, gap ((forest k r).fix y l) ((forest k r).fix w l) ≤ d)
    (z : Box (dilate k n)) :
    gap (compensate k r t g y z) (compensate k r t h w z) ≤
      gap (g (parent k n z)) (h (parent k n z)) + 4*(k:ℝ)*d := by
  apply (gap_mul (g (parent k n z)) _ (h (parent k n z)) _).trans
  apply add_le_add le_rfl
  have he := (follows_frame k t ((forest k r).fix y) _).distortion
    (follows_frame k t ((forest k r).fix w) _) hd (fun _ _ _ _ _ => hc _) (y := z) rfl
  simp only [frame_anchor,inv_one,mul_one] at he
  rwa [← right _ _ (frame k t ((forest k r).fix w) z),inv_mul_cancel_right,one_mul] at he

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.CellGauge
