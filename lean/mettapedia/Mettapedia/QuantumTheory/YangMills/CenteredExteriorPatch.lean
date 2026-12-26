import Mettapedia.QuantumTheory.YangMills.CenteredExteriorFrame
import Mettapedia.QuantumTheory.YangMills.CenteredTileMoments
import Mettapedia.QuantumTheory.YangMills.CenteredCellCost

/-!
# Lifting a punctured patch through a centered grid

The lift contains the full cells over the patch and avoids the hole.
A forest is used only through the existence of short paths of identity
links to retained cell centers. The paths can leave the starting cell.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior.Cube

open CenteredConnectors CenteredWords CenteredTileBound
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas
open CoverBox (box)
open PuncturedGauge (chord rim radius reach shellCost)

variable {n : Axis → ℕ} {R D r k : ℕ} {ε : ℝ}

theorem next_box (x : Box n) (i : Axis) : x + unit n i ∈ box 1 x := by
  refine CoverBox.mem_box.mpr ⟨basis i,?_,?_⟩
  · intro j
    by_cases h : j = i <;> simp [basis,h]
  · intro j
    by_cases h : j = i <;> simp [unit,basis,h]

/-- An unoriented path using only the gauge-fixed links. -/
inductive FixedPath (S : Set (Box n)) (U : Field (Box n) SU2) :
    ℕ → Box n → Box n → Prop
  | start {x} (hx : x ∈ S) : FixedPath S U 0 x x
  | edge {m x y z} (p : FixedPath S U m x y) (hz : z ∈ S)
      (h : ∃ i, (z = y + unit n i ∧ U (y,i) = 1) ∨ (y = z + unit n i ∧ U (z,i) = 1)) :
      FixedPath S U (m+1) x z

theorem FixedPath.travel {S : Set (Box n)} {U : Field (Box n) SU2} {m : ℕ} {x y : Box n}
    (p : FixedPath S U m x y) {g : Box n → SU2} {w : Box n} (hx : x ∈ box r w)
    (h : ∀ u i, u ∈ S → u ∈ box (r+m) w → u + unit n i ∈ S →
      u + unit n i ∈ box (r+m) w → gap (g u * U (u,i)) (g (u + unit n i)) ≤ ε) :
    y ∈ S ∧ y ∈ box (r+m) w ∧ gap (g x) (g y) ≤ m*ε := by
  induction p with
  | start hs => exact ⟨hs,hx,by simp [chord.self]⟩
  | @edge m x y z p hz ht ih =>
    have inc : box (r+m) w ⊆ box (r+(m+1)) w := CoverBox.mono (by omega) _
    obtain ⟨hy,hb,hc⟩ := ih hx fun u i hu hb hv hb' => h u i hu (inc hb) hv (inc hb')
    have step : z ∈ box (r+(m+1)) w ∧ gap (g y) (g z) ≤ ε := by
      obtain ⟨i,⟨rfl,he⟩|⟨rfl,he⟩⟩ := ht
      · have hb' := CoverBox.add hb (next_box y i)
        exact ⟨hb',by simpa only [he,mul_one] using h y i hy (inc hb) hz hb'⟩
      · have hb' := CoverBox.add hb (CoverBox.symm (next_box z i))
        rw [symm]
        exact ⟨hb',by simpa only [he,mul_one] using h z i hz hb' hy (inc hb)⟩
    refine ⟨hz,step.1,(triangle _ _ _).trans ((add_le_add hc step.2).trans_eq ?_)⟩
    rw [Nat.cast_succ,add_mul,one_mul]

variable [∀ i, NeZero (n i)] {o x : Box (dilate k n)}

theorem parent_anchor (k : ℕ) (u : Box n) : parent k n (anchor k n u) = u := by
  simpa [point,← Pi.zero_def] using parent_point u (k := k) (z := 0) (mem_tile.mpr (by simp))

theorem in_cell (k : ℕ) (x : Box (dilate k n)) :
    x ∈ box k (anchor k n (parent k n x)) := by
  obtain ⟨⟨u,⟨z,hz⟩⟩,rfl⟩ := (point_bij (n := n) k).surjective x
  change point k n u z ∈ box k (anchor k n (parent k n (point k n u z)))
  rw [parent_point u hz]
  exact CoverBox.mem_box.mpr ⟨z,fun i => abs_le.mpr (mem_tile.mp hz i),fun _ => rfl⟩

def liftSize (k r : ℕ) := 2*k+(2*k+1)*r

theorem preimage_box {u : Box (dilate k n)} (h : parent k n u ∈ box r (parent k n x)) :
    u ∈ box (liftSize k r) x := by
  have ha := CoverBox.add (CoverBox.symm (in_cell k x)) (Exchange.spread_box k r h)
  rw [show liftSize k r = k+(2*k+1)*r+k by unfold liftSize; omega]
  exact CoverBox.add ha (in_cell k u)

theorem preimage_rim {u : Box (dilate k n)}
    (h : parent k n u ∈ rim R (parent k n o) r (parent k n x)) :
    u ∈ rim R o (liftSize k r) x :=
  ⟨preimage_box h.1,fun hu => h.2 (parent_box o R hu)⟩


/-- Paths are required from all surviving fine vertices, including
those whose own cell center has been removed. -/
def Forest (R D k : ℕ) {n : Axis → ℕ} (o : Box (dilate k n))
    (U : Field (Box (dilate k n)) SU2) : Prop :=
  ∀ y, y ∉ box R o → ∃ u m, u ∉ box R (parent k n o) ∧ m ≤ D ∧
    FixedPath {v | v ∉ box R o} U m y (anchor k n u)

theorem liftSize_ge (k r : ℕ) : r ≤ liftSize k r := by
  unfold liftSize; nlinarith

theorem reach_ge (R r : ℕ) : r ≤ reach R r := by
  unfold reach; omega

def wide (k R D : ℕ) := liftSize k (reach R (D+1))

theorem wide_ge (k R D : ℕ) : D+1 ≤ wide k R D :=
  (reach_ge _ _).trans (liftSize_ge _ _)

variable {U : Field (Box (dilate k n)) SU2} {g : Box (dilate k n) → SU2}

theorem Forest.follow (f : Forest R D k o U) (he : 0 ≤ ε)
    (h : ∀ u i, u ∈ rim R o (wide k R D) x →
      u + unit _ i ∈ rim R o (wide k R D) x →
      gap (g u * U (u,i)) (g (u + unit _ i)) ≤ ε)
    {y : Box (dilate k n)} (hy : y ∈ rim R o 1 x) :
    ∃ u ∈ rim R (parent k n o) (D+1) (parent k n x),
      gap (g y) (g (anchor k n u)) ≤ D*ε := by
  obtain ⟨u,m,hu,hm,hp⟩ := f y hy.2
  have hh : 1 + m ≤ wide k R D := (by omega : 1 + m ≤ D+1).trans (wide_ge _ _ _)
  have hc := hp.travel (g := g) hy.1 fun v i hv hb hw hb' =>
    h v i ⟨CoverBox.mono hh x hb,hv⟩ ⟨CoverBox.mono hh x hb',hw⟩
  have ha := parent_box x (D+1) (CoverBox.mono (by omega) x hc.2.1)
  rw [parent_anchor] at ha
  exact ⟨u,⟨ha,hu⟩,hc.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) he)⟩

open CellGauge (two_paths Mask)

def faceSet (R : ℕ) {n : Axis → ℕ} (p : Box n) : Mask n :=
  fun u i j => u ∉ box R p ∧ u + unit n i ∉ box R p ∧ u + unit n j ∉ box R p ∧
    u + unit n i + unit n j ∉ box R p

def linkSet (R : ℕ) {n : Axis → ℕ} (p u : Box n) (i : Axis) : Prop :=
  u ∉ box R p ∧ u + unit n i ∉ box R p

def fineRadius (k R D : ℕ) := reach R (wide k R D)

def coarseRadius (R D : ℕ) := reach R (D+1)

def alignPrice (k R D : ℕ) := shellCost (radius R (wide k R D))

def drawPrice (k R D : ℕ) := 1 + 2 * ((10*k+1)*alignPrice k R D)

def massPrice (k R D : ℕ) := (2*D+1)*alignPrice k R D +
  16*radius R (D+1)*(1 + drawPrice k R D)

def Size (k R D : ℕ) (n : Axis → ℕ) : Prop :=
  (∀ i, 2 * radius R (wide k R D) + 1 < dilate k n i) ∧
  (∀ i, 2 * radius R (D+1) < n i)

structure Local (k R D : ℕ) {n : Axis → ℕ} (o x : Box (dilate k n))
    (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  far : Size k R D n
  flat : ∀ u ∈ box (fineRadius k R D) x, ∀ i j, faceSet R o u i j → front U u i j ≤ δ
  kernel : ∀ u ∈ box (coarseRadius R D) (parent k n x), ∀ i, linkSet R (parent k n o) u i →
    noise (rectangle k n) U V u i ≤ δ

variable {V : Field (Box n) SU2} {δ : ℝ}

theorem Local.transport (h : Local k R D o x U V δ) :
    ∃ g : Box (dilate k n) → SU2,
      (∀ u i, u ∈ rim R o (wide k R D) x → u + unit _ i ∈ rim R o (wide k R D) x →
        gap (g u * U (u,i)) (g (u + unit _ i)) ≤ alignPrice k R D * δ) ∧
      (∀ u i, u ∈ rim R (parent k n o) (coarseRadius R D) (parent k n x) →
        u + unit _ i ∈ rim R (parent k n o) (coarseRadius R D) (parent k n x) →
        gap (g (anchor k n u) * V (u,i)) (g (anchor k n (u + unit _ i))) ≤ drawPrice k R D * δ) := by
  obtain ⟨g,hg⟩ := PuncturedGauge.align (o := o) (x := x) chord h.nonneg U h.far.1
    (fun u i j hu hi hj hij => (two_paths U u i j).ge.trans
      (h.flat u hu.1 i j ⟨hu.2,hi.2,hj.2,hij.2⟩))
  refine ⟨g,hg,?_⟩
  have hf : Frame k U g (rim R (parent k n o) (coarseRadius R D) (parent k n x))
      (alignPrice k R D * δ) :=
    fun u i hu hv => hg u i (preimage_rim hu) (preimage_rim hv)
  have he : 0 ≤ alignPrice k R D * δ := by
    have := h.nonneg
    unfold alignPrice shellCost
    positivity
  intro u i hu hv
  refine (hf.output he V hu hv).trans ?_
  unfold drawPrice
  linarith only [h.kernel u hu.1 i ⟨hu.2,hv.2⟩]

private theorem pair {a b c d e : SU2} (h : gap (a*b) c ≤ ε) (h' : gap (c*d) e ≤ ε) :
    gap (a * (b*d)) e ≤ ε+ε := by
  rw [← mul_assoc]
  refine (triangle _ (c*d) _).trans (add_le_add ?_ h')
  rwa [right]

/-- The outgoing curvature needs neither a gauge condition on the
input field nor an estimate on any outgoing link value. -/
theorem Local.propagate (h : Local k R D o x U V δ) (i j : Axis)
    (hs : faceSet R (parent k n o) (parent k n x) i j) :
    front V (parent k n x) i j ≤ 4 * drawPrice k R D * δ := by
  obtain ⟨g,_,hg⟩ := h.transport
  let z := parent k n x
  let S := rim R (parent k n o) (coarseRadius R D) z
  have large : 1 + 1 ≤ coarseRadius R D := by unfold coarseRadius reach; omega
  have hz : z ∈ S := ⟨CoverBox.center _ _,hs.1⟩
  have hi : z + unit n i ∈ S :=
    ⟨CoverBox.mono (by omega) z (next_box z i),hs.2.1⟩
  have hj : z + unit n j ∈ S :=
    ⟨CoverBox.mono (by omega) z (next_box z j),hs.2.2.1⟩
  have hij : z + unit n i + unit n j ∈ S :=
    ⟨CoverBox.mono large z (CoverBox.add (next_box z i) (next_box _ j)),hs.2.2.2⟩
  have hji : z + unit n j + unit n i ∈ S := by rwa [add_right_comm]
  have ha := pair (hg z i hz hi) (hg _ j hi hij)
  have hb := pair (hg z j hz hj) (hg _ i hj hji)
  rw [add_right_comm z (unit n j) (unit n i),symm] at hb
  rw [two_paths,← left (g (anchor k n z))]
  exact (triangle _ _ _).trans ((add_le_add ha hb).trans_eq (by ring))

/-- Control in forest coordinates, with the held links included explicitly. -/
theorem Local.recover (h : Local k R D o x U V δ) (f : Forest R D k o U)
    (hv : ∀ u ∈ box (coarseRadius R D) (parent k n x), ∀ i, linkSet R (parent k n o) u i →
      gap (V (u,i)) 1 ≤ δ) {i : Axis} (hi : linkSet R o x i) :
    gap (U (x,i)) 1 ≤ massPrice k R D * δ := by
  obtain ⟨g,hg,hg'⟩ := h.transport
  have hd := h.nonneg
  have he : 0 ≤ alignPrice k R D * δ := by unfold alignPrice shellCost; positivity
  have h1 : x ∈ rim R o 1 x := ⟨CoverBox.center _ _,hi.1⟩
  have h2 : x + unit _ i ∈ rim R o 1 x := ⟨next_box _ _,hi.2⟩
  obtain ⟨a,ha,ha'⟩ := f.follow he hg h1
  obtain ⟨b,hb,hb'⟩ := f.follow he hg h2
  have hw : 1 ≤ wide k R D := (by omega : 1 ≤ D+1).trans (wide_ge _ _ _)
  have hc := hg x i ⟨CoverBox.center _ _,hi.1⟩ ⟨CoverBox.mono hw x h2.1,hi.2⟩
  have hn : 0 ≤ δ + drawPrice k R D * δ := by unfold drawPrice alignPrice shellCost; positivity
  have hs : gap (g (anchor k n a)) (g (anchor k n b)) ≤
      16*radius R (D+1)*(δ + drawPrice k R D * δ) := by
    refine PuncturedGauge.oscillation chord hn (fun z => g (anchor k n z)) h.far.2 ?_ ha hb
    intro u j hu hj
    refine (triangle _ _ _).trans (add_le_add ?_ (hg' u j hu hj))
    rw [symm]
    simpa only [mul_one] using
      (show gap (g (anchor k n u) * V (u,j)) (g (anchor k n u) * 1) ≤ δ by
        rw [left]; exact hv u hu.1 j ⟨hu.2,hj.2⟩)
  rw [symm] at hs ha'
  rw [← left (g x),mul_one]
  refine (triangle _ _ _).trans ((add_le_add hc ((triangle _ _ _).trans
    (add_le_add hb' ((triangle _ _ _).trans (add_le_add hs ha'))))).trans_eq ?_)
  unfold massPrice
  ring

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Exterior.Cube
