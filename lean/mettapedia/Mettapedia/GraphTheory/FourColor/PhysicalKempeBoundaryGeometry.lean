import Mettapedia.GraphTheory.FourColor.GoertzelV24PhysicalKempeNoncrossingClosure

/-! # Noncrossing of physical boundary mates at arbitrary width

Cyclic-arc witnesses are derived by arithmetic for every boundary length.
The spherical separator theorem then excludes alternating distinct physical
components. No independently selected matching or finite matching table is
used. The cyclic shore boundary and complementary-shore connectedness remain
explicit geometric hypotheses.
-/

namespace Mettapedia.GraphTheory.FourColor.PhysicalKempeBoundaryGeometry

open Equiv Equiv.Perm SimpleGraph SimpleGraphDartRotation
open GoertzelV24CyclicBondBoundary GoertzelV24FaceDualConnectedness
open GoertzelV24FaceOrbitIncidence GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24OpenTangleComposition GoertzelV24OrbitFaceCurvatureBulk
open GoertzelV24OrbitFaceTwoSided GoertzelV24PhysicalKempeNoncrossing
open GoertzelV24PhysicalKempeNoncrossingClosure
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24RotationCutDartDecomposition
open GoertzelV24VertexSidePrimalKempeTrail

noncomputable section

def Noncrossing {n : ℕ} (mate : Fin n → Fin n) : Prop :=
  ∀ i j, ¬ ((min i.val (mate i).val < min j.val (mate j).val ∧
    min j.val (mate j).val < max i.val (mate i).val ∧
    max i.val (mate i).val < max j.val (mate j).val) ∨
    (min j.val (mate j).val < min i.val (mate i).val ∧
    min i.val (mate i).val < max j.val (mate j).val ∧
    max j.val (mate j).val < max i.val (mate i).val))

def ArcWitness {n : ℕ} (cut separator left right : Fin n) : Prop :=
  ∃ leftSteps rightSteps : ℕ,
    (finRotate n)^[leftSteps] (finRotate n cut) = left ∧
    (finRotate n)^[rightSteps] right = cut ∧
    (∀ index, index < leftSteps →
      let port := (finRotate n)^[index] (finRotate n cut)
      port ≠ cut ∧ port ≠ separator) ∧
    (∀ index, index < rightSteps →
      let port := (finRotate n)^[index] right
      port ≠ cut ∧ port ≠ separator)

theorem rotate_iterate_val {n : ℕ} (i : Fin n) (k : ℕ) (hk : k < n) :
    ((finRotate n)^[k] i).val = (i.val + k) % n := by
  rw [← finCycle_eq_finRotate_iterate (k := ⟨k, hk⟩)]
  simp [finCycle_apply, Fin.val_add]

/-- The two open arcs associated with any four strictly ordered endpoints
are obtained uniformly, without enumerating the possible boundary sizes. -/
theorem arcWitness_of_lt {n : ℕ} (cut left separator right : Fin n)
    (hcl : cut < left) (hls : left < separator) (hsr : separator < right) :
    ArcWitness cut separator left right := by
  have hc := cut.isLt
  have hl := left.isLt
  have hs := separator.isLt
  have hr := right.isLt
  change cut.val < left.val at hcl
  change left.val < separator.val at hls
  change separator.val < right.val at hsr
  let a := left.val - cut.val - 1
  let b := n - right.val + cut.val
  have ha : a < n := by dsimp [a]; omega
  have hb : b < n := by dsimp [b]; omega
  have hstart : (finRotate n cut).val = cut.val + 1 := by
    have h := rotate_iterate_val cut 1 (by omega)
    simpa only [Function.iterate_one, Nat.mod_eq_of_lt (by omega : cut.val + 1 < n)]
      using h
  refine ⟨a, b, ?_, ?_, ?_, ?_⟩
  · apply Fin.ext
    rw [rotate_iterate_val _ a ha, hstart]
    have he : cut.val + 1 + a = left.val := by dsimp [a]; omega
    rw [he, Nat.mod_eq_of_lt hl]
  · apply Fin.ext
    rw [rotate_iterate_val _ b hb]
    have he : right.val + b = n + cut.val := by dsimp [b]; omega
    rw [he, Nat.add_mod]
    simp [Nat.mod_eq_of_lt hc]
  · intro index hi
    have hik : index < n := lt_trans hi ha
    have he : cut.val + 1 + index < left.val := by dsimp [a] at hi; omega
    have hv : ((finRotate n)^[index] (finRotate n cut)).val =
        cut.val + 1 + index := by
      rw [rotate_iterate_val _ index hik, hstart, Nat.mod_eq_of_lt (by omega)]
    constructor <;> intro h <;> have hv' := congrArg Fin.val h <;> rw [hv] at hv' <;> omega
  · intro index hi
    have hik : index < n := lt_trans hi hb
    have hv := rotate_iterate_val right index hik
    by_cases hsmall : right.val + index < n
    · rw [Nat.mod_eq_of_lt hsmall] at hv
      constructor <;> intro h <;> have hv' := congrArg Fin.val h <;>
        rw [hv] at hv' <;> omega
    · have hrem : right.val + index - n < cut.val := by dsimp [b] at hi; omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv
      constructor <;> intro h <;> have hv' := congrArg Fin.val h <;>
        rw [hv] at hv' <;> omega

universe u
variable {V I P : Type u} [Fintype V] [Fintype I] [Fintype P]
  [DecidableEq V] [DecidableEq I] [DecidableEq P] {n : ℕ}

def orderedMate (T : PortTangle V I P) (order : Fin n ≃ P)
    (hcubic : IsCubic T) (c : Coloring T) (proper : IsProper c)
    (pair : TaitColorPair) (i : Fin n) : Fin n :=
  order.symm (physicalMate T hcubic c proper pair (order i))

theorem orderedMate_involutive (T : PortTangle V I P) (order : Fin n ≃ P)
    (hcubic : IsCubic T) (c : Coloring T) (proper : IsProper c)
    (pair : TaitColorPair) (i : Fin n) :
    orderedMate T order hcubic c proper pair (orderedMate T order hcubic c proper pair i) = i := by
  simp [orderedMate, physicalMate_involutive]

theorem mate_min_eq_max {n : ℕ} (mate : Fin n → Fin n)
    (hinv : ∀ i, mate (mate i) = i) (i : Fin n) :
    mate (min i (mate i)) = max i (mate i) := by
  by_cases h : i ≤ mate i
  · rw [min_eq_left h, max_eq_right h]
  · have h' := le_of_not_ge h
    rw [min_eq_right h', max_eq_left h', hinv]

section Embedded
variable {W : Type*} [Fintype W] [DecidableEq W]
  {G : SimpleGraph W} [DecidableRel G.Adj]

local instance graphEdgeSetDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

/-- Every proper shore colouring supplies its own noncrossing physical mate.
The proof works at all cyclic boundary lengths. -/
theorem orderedMate_noncrossing
    (graphData : Data G)
    (htwoSided : OrbitFacesTwoSided graphData.toRotationSystem)
    (hdual : (interiorDualGraph (orbitFaceBoundary graphData.toRotationSystem)
      (Finset.univ : Finset (OrbitFace graphData.toRotationSystem))).Connected)
    (hconnected : G.Connected)
    (hsphere : OrbitSphericalCubicMapData graphData.toRotationSystem)
    (hcubic : graphData.toRotationSystem.IsCubic)
    (hrotation : VertexRotationCyclic graphData.toRotationSystem)
    (keep : W → Prop)
    (hcomplement : (G.induce {v | ¬keep v}).Connected)
    (data : CyclicBondBoundaryData graphData.toRotationSystem keep)
    (outer : RetainedDart graphData.toRotationSystem keep)
    (c : Coloring (vertexSidePortTangle graphData keep outer)) (proper : IsProper c)
    (pair : TaitColorPair) :
    Noncrossing (orderedMate (vertexSidePortTangle graphData keep outer) data.order
      (isCubic_vertexSidePortTangle graphData keep outer hcubic) c proper pair) := by
  let T := vertexSidePortTangle graphData keep outer
  let cubic := isCubic_vertexSidePortTangle graphData keep outer hcubic
  let mate := orderedMate T data.order cubic c proper pair
  have hinv := orderedMate_involutive T data.order cubic c proper pair
  have exclude (cut left separator right : Fin data.length)
      (hcl : cut < left) (hls : left < separator) (hsr : separator < right)
      (hcm : mate cut = separator) (hlm : mate left = right) : False := by
    obtain ⟨a,b,ha,hb,haAvoid,hbAvoid⟩ := arcWitness_of_lt cut left separator right hcl hls hsr
    have hcut : physicalMate T cubic c proper pair (data.order cut) = data.order separator := by
      simpa [mate, orderedMate] using congrArg data.order hcm
    have hleft : physicalMate T cubic c proper pair (data.order left) = data.order right := by
      simpa [mate, orderedMate] using congrArg data.order hlm
    have hcutActive : pairActiveDart c pair (.inr (data.order cut)) := by
      by_contra h
      have he := physicalMate_eq_self_of_inactive T cubic c proper pair (data.order cut) h
      exact (ne_of_lt (hcl.trans hls)) (data.order.injective (he.symm.trans hcut))
    have hleftActive : pairActiveDart c pair (.inr (data.order left)) := by
      by_contra h
      have he := physicalMate_eq_self_of_inactive T cubic c proper pair (data.order left) h
      exact (ne_of_lt (hls.trans hsr)) (data.order.injective (he.symm.trans hleft))
    have hcs := (physicalMate_eq_iff_of_active T cubic c proper pair _ _ hcutActive).mp hcut
    have hlspec := (physicalMate_eq_iff_of_active T cubic c proper pair _ _ hleftActive).mp hleft
    have distinct : ¬KempeConnected T c pair (.inr (data.order cut)) (.inr (data.order left)) := by
      intro h
      have he := (physicalMate_eq_iff_of_active T cubic c proper pair _ _ hcutActive).mpr
        ⟨data.order.injective.ne (ne_of_gt hcl),hleftActive,h⟩
      exact (ne_of_gt hls) (data.order.injective (hcut.symm.trans he))
    exact no_distinct_kempe_components_between_boundary_arcs
      graphData htwoSided hdual hconnected hsphere hcubic hrotation keep hcomplement data
      outer c pair cut separator left right (ne_of_lt (hcl.trans hls))
      (ne_of_lt (hls.trans hsr)) a b ha hb haAvoid hbAvoid
      ⟨ne_of_gt hcl,ne_of_lt hls⟩
      ⟨ne_of_gt (hcl.trans (hls.trans hsr)),ne_of_gt hsr⟩
      hcutActive hcs.2.1 hleftActive hlspec.2.1 hcs.2.2 hlspec.2.2 distinct
  intro i j crossing
  rcases crossing with h | h
  · exact exclude (min i (mate i)) (min j (mate j)) (max i (mate i)) (max j (mate j))
      h.1 h.2.1 h.2.2 (mate_min_eq_max mate hinv i) (mate_min_eq_max mate hinv j)
  · exact exclude (min j (mate j)) (min i (mate i)) (max j (mate j)) (max i (mate i))
      h.1 h.2.1 h.2.2 (mate_min_eq_max mate hinv j) (mate_min_eq_max mate hinv i)

end Embedded
end
end Mettapedia.GraphTheory.FourColor.PhysicalKempeBoundaryGeometry
