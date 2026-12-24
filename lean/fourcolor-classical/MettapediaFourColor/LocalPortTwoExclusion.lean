import MettapediaFourColor.LocalPortTwoAlign
import MettapediaFourColor.LocalPortTieRule
import MettapediaFourColor.LocalPortSixHigh
import MettapediaFourColor.LocalPortTileExclusion

/-!
# An isolated high vertex needs at least three hexagonal neighbours

Choose the two separated non-fives forced by the fan theorem. If
these are the only exceptions, their distances select a smaller
spherical map. Minimality is used only by the two reduction rules.
The bound applies to an arbitrary hub degree.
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
local instance runsRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance runsRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance runsRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance runsRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

theorem two_runs {n : ℕ} (d : (dualGraph A small pt).Dart)
    (degree : (dualGraph A small pt).degree d.fst = n + 5)
    (x y : Index n) (ne : x ≠ y) (prev : x ≠ y + 1) (next : y ≠ x + 1)
    (read : TwoRuns.Profile (Tile.degrees
      (rotation (original A small pt) (native A small pt)) d) x y) : False := by
  let R := rotation (original A small pt) (native A small pt)
  have cyc := MinimalExceptionalEmbedding.cyclic (original A small pt) (native A small pt)
  let e (j : Index n) := WheelNeighborhood.around R d (-j).val
  have size (j) : (dualGraph A small pt).degree (e j).fst = n + 5 := by
    unfold e
    rw [WheelNeighborhood.around_fst]
    exact degree
  rcases TwoRuns.align read ne prev next with ⟨j,q,even,apart,profile⟩|⟨j,a,b,h,profile⟩
  · apply ReferenceEvenWheelExclusion.exclude A small pt (e j) (size j) q _ even apart
    intro i
    have eq : petal R (e j) i = petal R d (i - j) := by
      simpa only [neg_neg,neg_add_rev,sub_eq_neg_add] using shift R cyc d degree j (-i)
    change (dualGraph A small pt).degree (petal R (e j) i) = _
    rw [eq]
    exact profile i
  apply partition_rule A small pt (Row.ordered (TwoRuns.fits h))
    (TwoRuns.valid h) (TwoRuns.solve h) (e j) (size j)
  intro i
  rw [shift R cyc d degree j i]
  exact profile i

theorem three_sixes (v : OrbitFace (original A small pt).toRotationSystem)
    (low : ∀ w, (dualGraph A small pt).Adj v w → (dualGraph A small pt).degree w ≤ 6) :
    3 ≤ Budget.other (dualGraph A small pt) v := by
  let G := dualGraph A small pt
  let R := rotation (original A small pt) (native A small pt)
  let geo := Native.geometry (original A small pt) (native A small pt)
  obtain ⟨y,z,vy,vz,diff,hy,hz,apart⟩ := separated_neighbours A small pt v
  let d : G.Dart := ⟨(v,y),vy⟩
  let n := G.degree v - 5
  have size : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (geo.minimum_degree v)).symm
  obtain ⟨i,hi⟩ := WheelNeighborhood.covers R d geo.cyclic size vy
  obtain ⟨j,hj⟩ := WheelNeighborhood.covers R d geo.cyclic size vz
  change petal R d i = y at hi
  change petal R d j = z at hj
  have ne : i ≠ j := fun e => diff (hi.symm.trans ((congrArg _ e).trans hj))
  have gap := mt (EvenWheelBoundaryReading.petal_edge_iff R d geo.cyclic size
    geo.triangular geo.triangle_facial i j).mpr (show ¬ G.Adj (petal R d i) (petal R d j) by
      rw [hi,hj]; exact apart)
  by_contra! h
  rw [Budget.row] at h
  let S := (G.neighborFinset v).filter (fun w => G.degree w ≠ 5)
  have sub : ({y,z} : Finset _) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr vy,hy⟩
    exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr vz,hz⟩
  have eq : ({y,z} : Finset _) = S := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_pair diff]
    exact Nat.le_of_lt_succ h)
  apply two_runs A small pt d size i j ne (fun e => gap (.inr e)) (fun e => gap (.inl e))
  intro t
  change G.degree (petal R d t) = _
  have bound : 5 ≤ G.degree (petal R d t) := geo.minimum_degree _
  have inc : G.Adj v (petal R d t) := EvenWheelBoundaryReading.petal_adjacent R d t
  have up : G.degree (petal R d t) ≤ 6 := low _ inc
  split
  · rename_i e
    rcases e with rfl|rfl
    · have no : G.degree (petal R d t) ≠ 5 := hi.symm ▸ hy
      omega
    have no : G.degree (petal R d t) ≠ 5 := hj.symm ▸ hz
    omega
  rename_i e
  by_contra non
  have mem : petal R d t ∈ S := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr inc,non⟩
  rw [← eq,Finset.mem_insert,Finset.mem_singleton,← hi,← hj] at mem
  have inj := EvenWheelBoundaryReading.petal_injective R d geo.cyclic size
  exact e (mem.imp (fun a => inj a) (fun a => inj a))

end
end FourColor.Augment.Local.Port.Wheel
