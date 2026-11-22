import MettapediaFourColor.FiveCycleConeDegree
import MettapediaFourColor.GraphFaceSideSpokes

/-!
# The actual star sector determines the degree in a filled shore

The two cut spokes are the sole changes of facial side around a port.
Counting the retained interval gives the cap degree. Across successive
ports the directed cycle darts have one consistent face side.
-/
namespace FourColor.FiveCycleSectorDegrees

open SimpleGraph Equiv Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere
open FiveCycleNativePorts (forward)
open FiveCycleNativeDegreeSum (backward cut_darts)

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (C : cycleGraph 5 ↪g G) (side : OrbitFace rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut rotation.toRotationSystem side (FiveCycleNativeDisk.cut C))

local notation "R" => rotation.toRotationSystem
local notation "face[" d "]" => dartOrbitFace R d

omit [Fintype V] [DecidableEq V] in
theorem backward_eq (i : Fin 5) : backward C i = (forward C (i - 1)).symm := by
  apply SimpleGraph.Dart.ext
  change (C i,C (i - 1)) = (C ((i - 1) + 1),C (i - 1))
  rw [sub_add_cancel]

private theorem flags_between (flag : ℕ → Prop) (a b : ℕ) (order : a ≤ b)
    (steps : ∀ t, a ≤ t → t < b → (flag t ↔ flag (t + 1))) : flag a ↔ flag b := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    by_cases eq : a = b + 1
    · rw [eq]
    · exact (ih (by omega) (fun t l r => steps t l (by omega))).trans
        (steps b (by omega) (by omega))

include sphere in
theorem sector (i : Fin 5) (d e : G.Dart)
    (positions : (d = backward C i ∧ e = forward C i) ∨
      (d = forward C i ∧ e = backward C i))
    (k : ℕ) (bound : k < G.degree (C i))
    (turn : WheelNeighborhood.around rotation d k = e) :
    (side (face[d.symm]) ↔ side (face[e])) ∧
      (side (face[e]) → (FiveCycleNativeCone.graph rotation C side cut).degree
        (FiveCycleNativeCone.port rotation C side cut i) = k + 2) := by
  have source : d.fst = C i := positions.elim (fun h => h.1 ▸ rfl) (fun h => h.1 ▸ rfl)
  have different : d ≠ e := by
    have index : ∀ i : Fin 5, i - 1 ≠ i + 1 := by decide +kernel
    intro same
    rcases positions with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact index i (C.injective (congrArg (fun a : G.Dart => a.snd) same))
    · exact index i (C.injective (congrArg (fun a : G.Dart => a.snd) same.symm))
  let n := G.degree (C i)
  have nPos : 0 < n := by omega
  have kPos : 0 < k := by
    by_contra! zero
    have : k = 0 := by omega
    subst k
    exact different (by simpa only [WheelNeighborhood.around,pow_zero,Perm.one_apply] using turn)
  let A := WheelNeighborhood.around rotation d
  let flag (t : ℕ) := side (face[A t])
  have initial : A 0 = d := by simp only [A,WheelNeighborhood.around,pow_zero,Perm.one_apply]
  have injective : Function.Injective (fun t : Fin n => A t.val) :=
    GraphFaceSideSpokes.injective rotation sphere.cyclic d (by rw [source]) nPos
  have pair : ({d,e} : Finset G.Dart) = {forward C i,backward C i} := by
    rcases positions with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Finset.pair_comm _ _
    · rfl
  have crossing (x : G.Dart) (atPort : x.fst = C i) :
      (R).edgeOf x ∈ FiveCycleNativeDisk.cut C ↔ x = d ∨ x = e := by
    have read := Finset.ext_iff.mp (cut_darts rotation C i) x
    rw [← pair] at read
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,atPort,Finset.mem_insert,
      Finset.mem_singleton] using read
  have next (t : ℕ) : side (face[(A t).symm]) ↔ flag (t + 1) := by
    have faceStep := dartOrbitFace_phi_eq R (A t).symm
    change face[rotation.vertexRotation (A t)] = face[(A t).symm] at faceStep
    rw [WheelNeighborhood.around_step] at faceStep
    exact (congrArg side faceStep.symm).to_iff
  have changeAt (t : ℕ) (present : A t = d ∨ A t = e) :
      flag (t + 1) ↔ ¬ flag t := by
    have edge := (crossing (A t) ((WheelNeighborhood.around_fst rotation d t).trans source)).mpr
      present
    have change := (cut (A t)).mp edge
    change (flag t ∧ ¬ side (face[(A t).symm])) ∨
      (side (face[(A t).symm]) ∧ ¬ flag t) at change
    rw [next] at change
    tauto
  have unchanged (t : ℕ) (short : t < n) (away : t ≠ 0) (notEnd : t ≠ k) :
      flag t ↔ flag (t + 1) := by
    have noCross : (R).edgeOf (A t) ∉ FiveCycleNativeDisk.cut C := by
      intro edge
      rcases (crossing (A t) ((WheelNeighborhood.around_fst rotation d t).trans source)).mp
          edge with first | last
      · exact away (congrArg Fin.val (injective (a₁ := ⟨t,short⟩) (a₂ := ⟨0,nPos⟩)
          (first.trans initial.symm)))
      · exact notEnd (congrArg Fin.val (injective (a₁ := ⟨t,short⟩) (a₂ := ⟨k,bound⟩)
          (last.trans turn.symm)))
    exact (NativeFaceShores.off_edge R _ side cut (A t) noCross).trans (next t)
  have inside (t : ℕ) (positive : 1 ≤ t) (early : t ≤ k) : flag t ↔ flag k :=
    flags_between flag t k early (fun j l r => unchanged j (by omega) (by omega) (by omega))
  have before : side (face[d.symm]) ↔ flag 1 := by rw [← initial]; exact next 0
  have last : flag k ↔ side (face[e]) := (congrArg (fun a => side (face[a])) turn).to_iff
  refine ⟨before.trans ((inside 1 (by omega) (by omega)).trans last),?_⟩
  intro selected
  have atEnd := last.mpr selected
  have right (t : ℕ) (positive : k < t) (valid : t ≤ n) : ¬ flag t := by
    have first := (changeAt k (Or.inr turn)).not.mpr (not_not_intro atEnd)
    exact (flags_between flag (k + 1) t (by omega)
      (fun j l r => unchanged j (by omega) (by omega) (by omega))).not.mp first
  have kept (t : ℕ) (valid : t < n) : NativeFaceSideRotation.keep R side (A t) ↔ t ≤ k := by
    change flag t ∨ side (face[(A t).symm]) ↔ t ≤ k
    rw [next]
    constructor
    · intro h
      by_contra! late
      exact h.elim (right t late valid.le) (right (t + 1) (by omega) (by omega))
    · intro h
      by_cases zero : t = 0
      · exact Or.inr (by rw [zero]; exact (inside 1 (by omega) (by omega)).mpr atEnd)
      · exact Or.inl ((inside t (by omega) h).mpr atEnd)
  rw [FiveCycleConeDegree.at_port rotation sphere C side cut i, EulerianDartDeletion.degree_eq]
  have count : (Finset.univ.filter (fun a : G.Dart =>
      NativeFaceSideRotation.keep R side a ∧ a.fst = C i)).card = k + 1 := by
    rw [← Fintype.card_fin (k + 1), ← Finset.card_univ]
    symm
    apply Finset.card_bij (fun t _ => A t.val)
    · intro t _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (kept t.val (by have := t.isLt; omega)).mpr (by have := t.isLt; omega),
        (WheelNeighborhood.around_fst rotation d _).trans source⟩
    · intro j _ l _ same
      apply Fin.ext
      exact congrArg (fun t : Fin n => t.val) (injective (a₁ := ⟨j.val,by have := j.isLt; omega⟩)
        (a₂ := ⟨l.val,by have := l.isLt; omega⟩) same)
    · intro a member
      obtain ⟨inSide,atPort⟩ := (Finset.mem_filter.mp member).2
      obtain ⟨t,short,read⟩ := FacialStarCompletion.covers rotation sphere.cyclic d a
        (atPort.trans source.symm)
      rw [source] at short
      have actual : NativeFaceSideRotation.keep R side (A t) := by
        rw [show A t = a from read]
        exact inSide
      have early := (kept t short).mp actual
      exact ⟨⟨t,by omega⟩,Finset.mem_univ _,read⟩
  change (Finset.univ.filter (fun a : G.Dart =>
      NativeFaceSideRotation.keep R side a ∧ a.fst = C i)).card + 1 = k + 2
  omega

include sphere cut in
theorem forward_faces (i : Fin 5) : side (face[forward C i]) ↔ side (face[forward C 0]) := by
  have adjacent (j : Fin 5) : side (face[forward C (j - 1)]) ↔ side (face[forward C j]) := by
    let d := backward C j
    let e := forward C j
    obtain ⟨k,bound,turn⟩ := FacialStarCompletion.covers rotation sphere.cyclic d e rfl
    have same := (sector rotation sphere C side cut j d e (Or.inl ⟨rfl,rfl⟩) k bound turn).1
    change side (face[(backward C j).symm]) ↔ side (face[forward C j]) at same
    simpa only [backward_eq,SimpleGraph.Dart.symm_symm] using same
  have one : side (face[forward C 0]) ↔ side (face[forward C 1]) := adjacent 1
  have two : side (face[forward C 1]) ↔ side (face[forward C 2]) := adjacent 2
  have three : side (face[forward C 2]) ↔ side (face[forward C 3]) := adjacent 3
  have four : side (face[forward C 3]) ↔ side (face[forward C 4]) := adjacent 4
  fin_cases i
  · rfl
  · exact one.symm
  · exact (one.trans two).symm
  · exact (one.trans (two.trans three)).symm
  · exact (one.trans (two.trans (three.trans four))).symm

end
end FourColor.FiveCycleSectorDegrees
