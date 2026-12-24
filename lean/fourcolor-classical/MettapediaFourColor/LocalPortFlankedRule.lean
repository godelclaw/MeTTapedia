import MettapediaFourColor.LocalPortFlankedLong
import MettapediaFourColor.LocalPortFlankedMiddle
import MettapediaFourColor.LocalPortFlankedShort
import MettapediaFourColor.LocalPortArcInduction

/-!
# A second high neighbour across a six

Take any edge from a six to a retained petal. Suppose the two
triangles containing the edge have third vertices of degree five.
If all three remaining neighbours of the six have degree five or six,
a single planar quotient and the corresponding exterior exchanges
restore a complete colouring. The retained degree is arbitrary.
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
local instance flankEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance flankAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance flankN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance flankF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _


local notation "G" => dualGraph A small pt
local notation "R" => rotation (original A small pt) (native A small pt)

theorem facing_rule {n s : ℕ} (O : Layout n (s + 2)) (h : Arc.Span O)
    {J : Type} {pins : Partition n (s + 2) J} (v : Arc.OpenPins pins O)
    {i : Fin (s + 2)} (diff : pins.petal (Arc.last n) ≠ pins.hub) (pin : pins.pin i = some pins.hub)
    (solve : Arc.Facing pins O i)
    (long : ∀ i : Fin (s + 2), i + 1 + 1 ≠ i)
    (d : (dualGraph A small pt).Dart)
    (degree : (dualGraph A small pt).degree d.fst = n + 5)
    (run : ∀ i : Index n, i ≠ Arc.last n → (dualGraph A small pt).degree
      (petal (rotation (original A small pt) (native A small pt)) d (-i)) = O.width i + 4) :
    False := by
  let D := original A small pt
  let sm := native A small pt
  let u := fun i : Index n => (dualGraph A small pt).degree (petal (rotation D sm) d (-i)) - 4
  have low (i : Index n) : 5 ≤ (dualGraph A small pt).degree (petal (rotation D sm) d (-i)) :=
    (Native.geometry D sm).minimum_degree _
  have pos (i) : 0 < u i := by
    have := low i
    unfold u
    omega
  have same (i) (hi : i ≠ Arc.last n) : u i = O.width i := by
    unfold u D sm
    rw [run i hi,Nat.add_sub_cancel]
  obtain ⟨k,nz,L,eq,a⟩ := Arc.fit O h u pos same
  have profile (i : Index n) : (dualGraph A small pt).degree
      (petal (rotation D sm) d (-i)) = L.width i + 4 := by
    rw [eq]
    exact (Nat.sub_add_cancel (le_trans (by decide : 4 ≤ 5) (low i))).symm
  obtain ⟨_,_,_,_,_,_,full,_⟩ := Arc.facing_reopen v a (Native.geometry D sm)
    (EvenWheelExteriorConnected.ambient_connected D sm) d degree profile (Region.supply A small pt)
    diff pin solve (Native.arc_divides D sm a d degree profile long)
  apply ActualDualContract.not_colorable D sm
  refine ⟨fun e => full e.fst, fun e same => full.valid e.adj same.symm, ?_⟩
  exact fun e => congrArg full ((rotation D sm).vertexRotation_fst e)

open Arc.Flanked

theorem flanked (d : (G).Dart) (degree : (G).degree d.fst = 1 + 5)
    (p : Index 1 → ℕ)
    (read : ∀ i, (G).degree (petal R d (-i)) = p i)
    (start : p 0 = 5) (endpt : p 4 = 5) (a : p 1 = 5 ∨ p 1 = 6)
    (b : p 2 = 5 ∨ p 2 = 6) (c : p 3 = 5 ∨ p 3 = 6) : False := by
  have row {k : ℕ} [NeZero k] (O : Layout 1 k)
      (a : p 1 = O.width 1 + 4) (b : p 2 = O.width 2 + 4) (c : p 3 = O.width 3 + 4)
      (first : O.width 0 = 1) (last : O.width 4 = 1) :
      ∀ i, i ≠ Arc.last 1 → (G).degree (petal R d (-i)) = O.width i + 4 := by
    intro i hi
    rw [read]
    fin_cases i
    · exact start.trans (congrArg (· + 4) first.symm)
    · exact a
    · exact b
    · exact c
    · exact endpt.trans (congrArg (· + 4) last.symm)
    exact False.elim (hi rfl)
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c
  · exact open_rule A small pt _ P55555.span P55555.allowed P55555.solve
      (by decide +kernel) d degree (row _ a b c rfl rfl)
  · exact open_rule A small pt _ P55565.span P55565.allowed P55565.solve
      (by decide +kernel) d degree (row _ a b c rfl rfl)
  · exact open_rule A small pt _ P55655.span P55655.allowed P55655.solve
      (by decide +kernel) d degree (row _ a b c rfl rfl)
  · exact open_rule A small pt _ P55665.span P55665.allowed P55665.solve
      (by decide +kernel) d degree (row _ a b c rfl rfl)
  · exact open_rule A small pt _ P56555.span P56555.allowed P56555.solve
      (by decide +kernel) d degree (row _ a b c rfl rfl)
  · exact open_rule A small pt _ P56565.span P56565.allowed P56565.solve
      (by decide +kernel) d degree (row _ a b c rfl rfl)
  · exact open_rule A small pt _ P56655.span P56655.allowed P56655.solve
      (by decide +kernel) d degree (row _ a b c rfl rfl)
  · exact facing_rule A small pt _ P56665.span P56665.allowed
      (by decide +kernel) (i := 2) rfl P56665.solve
      (by decide +kernel) d degree (row _ a b c rfl rfl)

theorem second_high_six {x y : OrbitFace (original A small pt).toRotationSystem}
    (six : (dualGraph A small pt).degree x = 6) (xy : (dualGraph A small pt).Adj x y)
    (both : ∀ z, (dualGraph A small pt).Adj x z → (dualGraph A small pt).Adj y z →
      (dualGraph A small pt).degree z = 5) :
    ∃ z, (dualGraph A small pt).Adj x z ∧ z ≠ y ∧ 7 ≤ (dualGraph A small pt).degree z := by
  by_contra! h
  let X := dualGraph A small pt
  let S := rotation (original A small pt) (native A small pt)
  have geo := Native.geometry (original A small pt) (native A small pt)
  let e : X.Dart := ⟨(x,y),xy⟩
  let d := S.vertexRotation.symm e
  have move : S.vertexRotation d = e := S.vertexRotation.apply_symm_apply _
  have fst : d.fst = x :=
    (S.vertexRotation_fst d).symm.trans (congrArg (fun r : X.Dart => r.fst) move)
  have deg : X.degree d.fst = 1 + 5 := by rw [fst]; exact six
  let p := fun i : Index 1 => petal S d (-i)
  have py : p 5 = y := by
    change petal S d (-(5 : Index 1)) = _
    rw [show -(5 : Index 1) = 1 by decide +kernel]
    change (WheelNeighborhood.around S d 1).snd = _
    rw [WheelNeighborhood.around,pow_one,move]
  have spoke (i) : X.Adj x (p i) := fst ▸ EvenWheelBoundaryReading.petal_adjacent S d (-i)
  have common (i : Index 1) (a : -i = -(5 : Index 1) + 1 ∨ -(5 : Index 1) = -i + 1) :
      X.degree (p i) = 5 :=
    both _ (spoke i) (py ▸ (EvenWheelBoundaryReading.petal_edge_iff S d geo.cyclic deg
      geo.triangular geo.triangle_facial (-(5 : Index 1)) (-i)).mpr a)
  have low (i : Index 1) (ne : i ≠ 5) : X.degree (p i) = 5 ∨ X.degree (p i) = 6 := by
    have small : X.degree (p i) < 7 :=
      h _ (spoke i) (fun eq => ne (neg_injective
        (EvenWheelBoundaryReading.petal_injective S d geo.cyclic deg (eq.trans py.symm))))
    have large : 5 ≤ X.degree (p i) := geo.minimum_degree _
    omega
  exact flanked A small pt d deg (fun i => X.degree (p i)) (fun _ => rfl)
    (common 0 (by decide +kernel)) (common 4 (by decide +kernel))
    (low 1 (by decide +kernel)) (low 2 (by decide +kernel)) (low 3 (by decide +kernel))

end
end FourColor.Augment.Local.Port.Wheel
