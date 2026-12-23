import MettapediaFourColor.LocalPortFanRestore
import MettapediaFourColor.LocalPortRegionSupply
import MettapediaFourColor.LocalPortNecklace

/-!
# Neighbours required by the fan reduction

At every vertex at least two neighbours have degree different from
five. At a vertex of even degree they cannot all lie on one rim edge.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion
open MinimalExceptionalEmbedding (rotation)
open EvenWheelBoundaryReading (Index petal)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance runFanEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance runFanAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance runFanN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance runFanF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

theorem fan_rule {n : ℕ} (d : (dualGraph A small pt).Dart)
    (degree : (dualGraph A small pt).degree d.fst = n + 5)
    (run : ∀ i : Index n, i.val < n + 3 → (dualGraph A small pt).degree
      (petal (rotation (original A small pt) (native A small pt)) d i) = 5)
    (tip_five : (n + 3) % 2 = 1 → (dualGraph A small pt).degree
      (petal (rotation (original A small pt) (native A small pt)) d (Fan.tip n)) = 5) : False := by
  let D := original A small pt
  let sm := native A small pt
  obtain ⟨full⟩ := Fan.colour (Native.geometry D sm) d degree
    (EvenWheelExteriorConnected.ambient_connected D sm) (Region.supply A small pt) run tip_five
  apply ActualDualContract.not_colorable D sm
  refine ⟨fun e => full e.fst, fun e same => full.valid e.adj same.symm, ?_⟩
  exact fun e => congrArg full ((rotation D sm).vertexRotation_fst e)

theorem fan_gap {n : ℕ} (d : (dualGraph A small pt).Dart)
    (degree : (dualGraph A small pt).degree d.fst = n + 5) (k : Index n) :
    ∃ i : Index n, i ≠ k ∧ ((n + 5) % 2 = 0 → i + 1 ≠ k) ∧ (dualGraph A small pt).degree
      (petal (rotation (original A small pt) (native A small pt)) d i) ≠ 5 := by
  let R := rotation (original A small pt) (native A small pt)
  let j := Fan.root n - k
  let e := WheelNeighborhood.around R d (-j).val
  have size : (dualGraph A small pt).degree e.fst = n + 5 := by
    rw [WheelNeighborhood.around_fst]
    exact degree
  have read (i : Index n) : petal R e i = petal R d (i-j) := by
    simpa only [neg_neg,neg_add_rev,sub_eq_neg_add] using
      shift R (MinimalExceptionalEmbedding.cyclic _ _) d degree j (-i)
  have last : Fan.root n - j = k := sub_sub_cancel _ _
  have avoid {i : Index n} (l : i.val ≤ n + 3)
      (s : (n + 5) % 2 = 0 → i.val < n+3) :
      i-j ≠ k ∧ ((n + 5) % 2 = 0 → i-j+1 ≠ k) := by
    constructor
    · intro eq
      have h := congrArg Fin.val (sub_left_inj.mp (eq.trans last.symm))
      dsimp [Fan.root] at h
      omega
    intro ev eq
    rw [sub_add_eq_add_sub] at eq
    have h := congrArg Fin.val (sub_left_inj.mp (eq.trans last.symm))
    rw [Fan.advance i (by omega)] at h
    dsimp [Fan.root] at h
    specialize s ev
    omega
  by_contra! h
  refine fan_rule A small pt e size ?_ ?_
  · intro i l
    rw [read]
    obtain ⟨a,b⟩ := avoid (i := i) l.le (fun _ => l)
    exact h _ a b
  intro o
  rw [read]
  obtain ⟨a,b⟩ := avoid (i := Fan.tip n) (le_refl _) (by intro ev; omega)
  exact h _ a b

theorem two_other (v : OrbitFace (original A small pt).toRotationSystem) :
    ∃ y z, (dualGraph A small pt).Adj v y ∧ (dualGraph A small pt).Adj v z ∧ y ≠ z ∧
      (dualGraph A small pt).degree y ≠ 5 ∧ (dualGraph A small pt).degree z ≠ 5 ∧
      ((dualGraph A small pt).degree v % 2 = 0 → ¬(dualGraph A small pt).Adj y z ∨
        ∃ w, (dualGraph A small pt).Adj v w ∧ w ≠ y ∧ w ≠ z ∧
          (dualGraph A small pt).degree w ≠ 5) := by
  let G := dualGraph A small pt
  let R := rotation (original A small pt) (native A small pt)
  have geo := Native.geometry (original A small pt) (native A small pt)
  have large : 5 ≤ G.degree v := geo.minimum_degree v
  obtain ⟨w,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := v)).mp (by omega)
  let d : G.Dart := ⟨(v,w),e⟩
  let n := G.degree v - 5
  have size : G.degree d.fst = n + 5 := (Nat.sub_add_cancel large).symm
  have inj := EvenWheelBoundaryReading.petal_injective R d geo.cyclic size
  have edge := EvenWheelBoundaryReading.petal_adjacent (n := n) R d
  obtain ⟨i,_,_,hi⟩ := fan_gap A small pt d size 0
  obtain ⟨j,ji,prev,hj⟩ := fan_gap A small pt d size i
  refine ⟨_,_,edge i,edge j,inj.ne ji.symm,hi,hj,fun even => ?_⟩
  have ev : (n + 5) % 2 = 0 := size ▸ even
  by_cases adj : G.Adj (petal R d i) (petal R d j)
  · have next := ((EvenWheelBoundaryReading.petal_edge_iff R d geo.cyclic size geo.triangular
      geo.triangle_facial i j).mp adj).resolve_right (Ne.symm (prev ev))
    obtain ⟨k,kj,prior,hk⟩ := fan_gap A small pt d size j
    have ki : k ≠ i := fun same => prior ev ((congrArg (· + 1) same).trans next.symm)
    exact .inr ⟨_,edge k,inj.ne ki,inj.ne kj,hk⟩
  exact .inl adj

end
end FourColor.Augment.Local.Port.Wheel
