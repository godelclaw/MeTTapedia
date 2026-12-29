import Mettapedia.QuantumTheory.YangMills.PuncturedPatch

/-!
# Local gauge-equivariant replacement in a cube

On the shell keep the original ordered links and use the fixed tree to
the upper corner. In the hole use an ordered connector to the same corner
to choose the interior frames. In those frames the new links meeting the
hole are identity. The curvature estimate on the whole rectangle uses
only the shell plaquettes, for arbitrary values of the original interior.
-/

set_option autoImplicit false
noncomputable section

open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)

variable {G : Type*} [Group G] {a b x : Site} {i : Axis} {N R : ℕ}

theorem tree_gauge (hr : Surrounds a b R) (hx : x ∈ outside a b R)
    (U : Field Site G) (g : Site → G) :
    tree (outside a b R) b (gauge basis g U) x =
      g b * tree (outside a b R) b U x * (g x)⁻¹ := by
  induction hnx : height x b using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h : x = b
    · simp [h,tree_root]
    obtain ⟨j,hj,hstep⟩ := tree_parent hr hx h
    rw [previous j hj.1.2] at hnx
    apply mul_right_cancel (b := CenteredWords.gauge basis g U (x,j))
    rw [hstep, ih _ (by omega) hj rfl, ← hstep U]
    simp [CenteredWords.gauge,mul_assoc]

/-- Every path starts at the same vertex. Interior transports can cross
the hole. They need no smallness bound. -/
def repairFrame (a b : Site) (R : ℕ) (U : Field Site G) (x : Site) : G :=
  if x ∈ outside a b R then tree (outside a b R) b U x
  else run basis U b (connector (x-b,1))

theorem repairFrame_gauge (hr : Surrounds a b R) (U : Field Site G) (g : Site → G) (x : Site) :
    repairFrame a b R (gauge basis g U) x = g b * repairFrame a b R U x * (g x)⁻¹ := by
  by_cases hx : x ∈ outside a b R
  · simp [repairFrame,hx,tree_gauge hr hx]
  · simp [repairFrame,hx,run_gauge,displacement]

def replaceLink (a b : Site) (R : ℕ) (x : Site) (i : Axis) : Prop :=
  x ∈ Set.Icc a b ∧ x + basis i ∈ Set.Icc a b ∧
    ¬ (x ∈ outside a b R ∧ x + basis i ∈ outside a b R)

def repair (a b : Site) (R : ℕ) (U : Field Site G) : Field Site G :=
  fun l => if replaceLink a b R l.1 l.2 then
    (repairFrame a b R U l.1)⁻¹ * repairFrame a b R U (l.1 + basis l.2)
  else U l

theorem repair_gauge (hr : Surrounds a b R) (U : Field Site G) (g : Site → G) :
    repair a b R (gauge basis g U) = gauge basis g (repair a b R U) := by
  funext l
  simp only [repair,repairFrame_gauge hr]
  by_cases h : replaceLink a b R l.1 l.2 <;> simp [h,CenteredWords.gauge,repair,mul_assoc]

theorem repair_eq (U : Field Site G) (h : ¬ replaceLink a b R x i) :
    repair a b R U (x,i) = U (x,i) := by simp [repair,h]

theorem repair_continuous (a b : Site) (R : ℕ) :
    Continuous (repair (G := SU2) a b R) := by
  have he (y : Site) : Continuous (fun U : Field Site SU2 => repairFrame a b R U y) := by
    unfold repairFrame
    split_ifs
    · have h := (continuous_apply y).comp (tree_continuous (G := SU2) (outside a b R) b)
      exact h
    · exact SU2CenteredBlock.continuous_run _ _ _
  apply continuous_pi
  intro l
  unfold repair
  split_ifs
  · exact (he _).inv.mul (he _)
  · exact continuous_apply _

theorem repair_aligned {δ : ℝ} {d : G → G → ℝ} {U : Field Site G}
    (hd : Invariant d) (hn : 0 ≤ δ) (hr : Surrounds a b R) (hw : Width N a b)
    (hc : Control d U (outside a b R) δ) :
    Aligned d (repair a b R U) (Set.Icc a b) (repairFrame a b R U) (treeCost N * δ) := by
  intro y j hy hj
  by_cases h : y ∈ outside a b R ∧ y + basis j ∈ outside a b R
  · rw [repair_eq U (fun h' => h'.2.2 h)]
    simpa [repairFrame,h.1,h.2] using tree_align hd hn hr hw hc y j h.1 h.2
  · have hh : replaceLink a b R y j := ⟨hy,hj,h⟩
    simp [repair,hh,mul_inv_cancel_left,hd.self]
    unfold treeCost shellCost
    positivity

theorem repair_control {δ : ℝ} {d : G → G → ℝ} {U : Field Site G}
    (hd : Invariant d) (hn : 0 ≤ δ) (hr : Surrounds a b R) (hw : Width N a b)
    (hc : Control d U (outside a b R) δ) :
    Control d (repair a b R U) (Set.Icc a b) (4 * (treeCost N * δ)) :=
  (repair_aligned hd hn hr hw hc).squares hd
open SU2CenteredBlock
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)

variable {n : Axis → ℕ} {o : Box n} {m : ℕ}

def readBox (o : Box n) (U : Field (Box n) G) : Field Site G :=
  fun l => U (shift o l.1,l.2)

private def offset (m : ℕ) (o y : Box n) : Site :=
  if h : y ∈ box m o then (box_eq.mp h).choose else 0

/-- Single selected cube. On an injective lift, the result is independent
of the witness used to locate each base point. -/
def torusRepair (m R : ℕ) (o : Box n) (U : Field (Box n) G) : Field (Box n) G :=
  fun l => if l.1 ∈ box m o then
    repair (-(top m)) (top m) R (readBox o U) (offset m o l.1,l.2) else U l

theorem read_repair (hn : ∀ i, 2*m < n i) (R : ℕ) (o : Box n) (U : Field (Box n) G)
    (hx : x ∈ block m) (i : Axis) :
    readBox o (torusRepair m R o U) (x,i) =
      repair (-(top m)) (top m) R (readBox o U) (x,i) := by
  have h : shift o x ∈ box m o := box_eq.mpr ⟨x,hx,rfl⟩
  have he : offset m o (shift o x) = x := by
    rw [offset,dite_eq_left h]
    exact shift_inj hn o (box_eq.mp h).choose_spec.1 hx (box_eq.mp h).choose_spec.2
  change torusRepair m R o U (shift o x,i) = _
  simp [torusRepair,h,he]

theorem torusRepair_gauge (hm : R < m) (o : Box n) (U : Field (Box n) G)
    (g : Box n → G) :
    torusRepair m R o (CenteredWords.gauge (unit n) g U) =
      CenteredWords.gauge (unit n) g (torusRepair m R o U) := by
  have he : readBox o (CenteredWords.gauge (unit n) g U) =
      CenteredWords.gauge basis (g ∘ shift o) (readBox o U) := by
    funext l
    simp [readBox,CenteredWords.gauge,shift_step]
  funext l
  rcases l with ⟨y,i⟩
  by_cases hy : y ∈ box m o
  · have hs : shift o (offset m o y) = y := by
      rw [offset,dite_eq_left hy]
      exact (box_eq.mp hy).choose_spec.2
    simp only [torusRepair,he,repair_gauge (Patch.surrounds hm)]
    simp [CenteredWords.gauge,torusRepair,hy,shift_step,hs]
  · simp [CenteredWords.gauge,torusRepair,hy]

theorem torusRepair_continuous (m R : ℕ) (o : Box n) :
    Continuous (torusRepair (G := SU2) m R o) := by
  have h : Continuous (readBox (G := SU2) o) := continuous_pi fun _ => continuous_apply _
  apply continuous_pi
  intro l
  unfold torusRepair
  split_ifs
  · have he := (continuous_apply (offset m o l.1,l.2)).comp
      ((repair_continuous (-(top m)) (top m) R).comp h)
    exact he
  · exact continuous_apply _

theorem torusRepair_eq (hn : ∀ i, 2*m < n i) (U : Field (Box n) G) {y : Box n}
    (hy : y ∉ box R o) (hi : y + unit n i ∉ box R o) :
    torusRepair m R o U (y,i) = U (y,i) := by
  by_cases h : y ∈ box m o
  · obtain ⟨x,hx,rfl⟩ := box_eq.mp h
    change readBox o (torusRepair m R o U) (x,i) = _
    rw [read_repair hn R o U hx]
    have hs (a : Site) (ha : a ∈ block m) (hu : shift o a ∉ box R o) :
        a ∈ outside (-(top m)) (top m) R := by
      have h' : a ∉ block R := fun hr => hu (box_eq.mpr ⟨a,hr,rfl⟩)
      simp only [mem_block,not_forall,abs_le,not_and_or,not_le] at h'
      exact ⟨ha,by simpa only [or_comm] using h'⟩
    refine repair_eq _ fun hp => hp.2.2 ⟨hs x hx hy,hs _ hp.2.1 ?_⟩
    rwa [shift_step]
  · simp [torusRepair,h]

theorem torusRepair_control {δ : ℝ} {d : G → G → ℝ} {U : Field (Box n) G}
    (hd : Invariant d) (he : 0 ≤ δ) (hm : R < m) (hn : ∀ i, 2*m < n i)
    (hc : Control d (readBox o U) (outside (-(top m)) (top m) R) δ) :
    Control d (readBox o (torusRepair m R o U)) (block m) (4 * (treeCost m * δ)) := by
  intro x i j hx hi hj hij
  rw [read_repair hn R o U hx,read_repair hn R o U hi,
    read_repair hn R o U hx,read_repair hn R o U hj]
  exact repair_control hd he (Patch.surrounds hm) (width m) hc x i j hx hi hj hij

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge
