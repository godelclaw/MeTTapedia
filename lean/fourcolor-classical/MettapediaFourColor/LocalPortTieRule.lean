import MettapediaFourColor.LocalPortTieDisk
import MettapediaFourColor.LocalPortTieRestore
import MettapediaFourColor.LocalPortFanRule

/-!
# Excluding every fan with just two consecutive exceptions

For odd degree the last five supplies the tie and the disk
supplies the exchanges. For even degree the path alone suffices.
Only the smaller planar quotient invokes reference minimality.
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
local instance tieFanEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance tieFanAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance tieFanN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance tieFanF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

theorem odd_fan {n : ℕ} (d : (dualGraph A small pt).Dart)
    (degree : (dualGraph A small pt).degree d.fst = n + 5)
    (odd : n % 2 = 0)
    (run : ∀ i : Index n, i.val < n + 3 → (dualGraph A small pt).degree
      (petal (rotation (original A small pt) (native A small pt)) d i) = 5) : False := by
  let D := original A small pt
  let sm := native A small pt
  have b := Fan.Tie.ordered (Native.geometry D sm) d degree (fun i l => run i (by omega))
  obtain ⟨c,ok⟩ := b.row.colour (Native.geometry D sm)
    (EvenWheelExteriorConnected.ambient_connected D sm) (Region.supply A small pt)
    (Fan.Tie.disk D sm b) odd
    (Fan.thin (Native.geometry D sm) d degree _ (run _ (by simp [Fan.Tie.hinge])))
  let C := PhysicalKempeBoundary.palette.symm ∘ c
  apply ActualDualContract.not_colorable D sm
  refine ⟨fun e => C e.fst,fun e same => ?_,
    fun e => congrArg C ((rotation D sm).vertexRotation_fst e)⟩
  exact ok e.adj (PhysicalKempeBoundary.palette.symm.injective same.symm)

theorem fan_limit {n : ℕ} (d : (dualGraph A small pt).Dart)
    (degree : (dualGraph A small pt).degree d.fst = n + 5)
    (run : ∀ i : Index n, i.val < n + 3 → (dualGraph A small pt).degree
      (petal (rotation (original A small pt) (native A small pt)) d i) = 5) : False := by
  by_cases odd : n % 2 = 0
  · exact odd_fan A small pt d degree odd run
  exact fan_rule A small pt d degree run (fun t => False.elim (by omega))

theorem miss_pair {n : ℕ} (d : (dualGraph A small pt).Dart)
    (degree : (dualGraph A small pt).degree d.fst = n + 5) (k : Index n) :
    ∃ i : Index n, i ≠ k ∧ i + 1 ≠ k ∧ (dualGraph A small pt).degree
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
  by_contra! h
  apply fan_limit A small pt e size
  intro i l
  rw [read]
  apply h
  · intro eq
    have := congrArg Fin.val (sub_left_inj.mp (eq.trans last.symm))
    dsimp [Fan.root] at this
    omega
  intro eq
  rw [sub_add_eq_add_sub] at eq
  have g := congrArg Fin.val (sub_left_inj.mp (eq.trans last.symm))
  rw [Fan.advance i (by omega)] at g
  dsimp [Fan.root] at g
  omega

private theorem notThree {n : ℕ} (i : Index n) : i + 1 + 1 + 1 ≠ i := by
  intro e
  have eq : i + (1 + 1 + 1) = i + 0 := by simpa only [add_assoc,add_zero] using e
  have t := congrArg Fin.val (add_left_cancel eq)
  simp only [Fin.val_add,Fin.val_one,Fin.val_zero,Nat.mod_eq_of_lt (by omega : 1 + 1 < n + 5),
    Nat.mod_eq_of_lt (by omega : 1 + 1 + 1 < n + 5)] at t
  omega

theorem separated_neighbours (v : OrbitFace (original A small pt).toRotationSystem) :
    ∃ y z, (dualGraph A small pt).Adj v y ∧ (dualGraph A small pt).Adj v z ∧ y ≠ z ∧
      (dualGraph A small pt).degree y ≠ 5 ∧ (dualGraph A small pt).degree z ≠ 5 ∧
      ¬(dualGraph A small pt).Adj y z := by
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
  have chord := EvenWheelBoundaryReading.petal_edge_iff R d geo.cyclic size geo.triangular
      geo.triangle_facial
  obtain ⟨i,_,_,hi⟩ := miss_pair A small pt d size 0
  obtain ⟨j,ji,prev,hj⟩ := miss_pair A small pt d size i
  by_cases a : G.Adj (petal R d i) (petal R d j)
  · have step := ((chord _ _).mp a).resolve_right (Ne.symm prev)
    obtain ⟨k,kj,prior,hk⟩ := miss_pair A small pt d size j
    have ki : k ≠ i := fun same => prior ((congrArg (· + 1) same).trans step.symm)
    by_cases b : G.Adj (petal R d j) (petal R d k)
    · have step' := ((chord _ _).mp b).resolve_right (Ne.symm prior)
      refine ⟨_,_,edge i,edge k,inj.ne ki.symm,hi,hk,fun c => ?_⟩
      have g := ((chord _ _).mp c).resolve_left (fun f => kj (f.trans step.symm))
      rw [step',step] at g
      exact notThree i g.symm
    exact ⟨_,_,edge j,edge k,inj.ne kj.symm,hj,hk,b⟩
  exact ⟨_,_,edge i,edge j,inj.ne ji.symm,hi,hj,a⟩

end
end FourColor.Augment.Local.Port.Wheel
