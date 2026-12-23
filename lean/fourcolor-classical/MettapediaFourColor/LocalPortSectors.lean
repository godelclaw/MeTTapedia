import MettapediaFourColor.LocalPortLayers

/-!
# Each exterior corner has exactly its assigned boundary sector

An exterior step at petal i in the star rotation goes from slot
r+1 to slot r. The reverse order traces the boundary of the hole.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {n k : ℕ} [NeZero k]
namespace Layout
variable (L : Layout n k)
variable {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)
  (ord : L.Ordered)

abbrev atPetal (i : Index n) :=
  EvenWheelBoundaryReading.base R d geo.cyclic degree geo.triangular (-i)

theorem begin_core (i : Index n) (p : ℕ) (h : p < 3) :
    point geo d degree i p ∈ core G d.fst := by
  interval_cases p
  · exact .inr (petal_adjacent R d (-i+1))
  · exact .inl (around_one _ _ _ _ _ (-i))
  exact .inr (by rw [point,around_two]; exact petal_adjacent R d _)

omit [NeZero k] in
include profile in
theorem position (i : Index n) {v} (link : G.Adj (petal R d (-i)) v) (far : v ∉ core G d.fst) :
    ∃ p, 3 ≤ p ∧ p < L.width i + 4 ∧ point geo d degree i p = v := by
  obtain ⟨p,h⟩ := WheelNeighborhood.covers R (atPetal geo d degree i) geo.cyclic (profile i) link
  refine ⟨p.val,?_,p.isLt,h⟩
  exact le_of_not_gt (fun lower => far
    ((show point geo d degree i p.val = v from h) ▸ begin_core geo d degree i p.val lower))

theorem seen (i : Index n) {v} (link : G.Adj (petal R d (-i)) v) (far : v ∉ core G d.fst) :
    ∃ t : Fin (L.width i + 1), L.z geo d degree profile ord (L.slot i t.val) = v := by
  obtain ⟨p,low,hi,h⟩ := L.position geo d degree profile i link far
  refine ⟨⟨L.width i + 3 - p,by omega⟩,?_⟩
  change L.z geo d degree profile ord (L.slot i (L.width i + 3 - p)) = v
  rwa [read _ _ _ _ _ _ _ _ (by omega),
    show L.width i + 3 - (L.width i + 3 - p) = p by omega]

theorem forward (j : Fin k) :
    ∃ i : Index n, Corner R (petal R d (-i))
      (L.z geo d degree profile ord (j+1)) (L.z geo d degree profile ord j) := by
  obtain ⟨i,t,lt,rfl⟩ := ord.covers j
  refine ⟨i,?_⟩
  rw [← step,L.read geo d degree profile ord _ _ lt,L.read geo d degree profile ord _ _ lt.le]
  have h := RotationStarArc.corner R (atPetal geo d degree i) (L.width i + 2 - t)
  rw [show L.width i + 3 - (t+1) = L.width i + 2 - t by omega,
    show L.width i + 3 - t = (L.width i + 2 - t) + 1 by omega]
  exact h

theorem backward (i : Index n) {v w} (c : Corner R (petal R d (-i)) v w)
    (fv : v ∉ core G d.fst) (fw : w ∉ core G d.fst) :
    ∃ j, w = L.z geo d degree profile ord j ∧ v = L.z geo d degree profile ord (j+1) := by
  obtain ⟨p,lo,hi,h⟩ := L.position geo d degree profile i c.1 fv
  obtain ⟨q,low,high,t⟩ := L.position geo d degree profile i c.2.1 fw
  let a : Fin (L.width i + 4) := ⟨p,hi⟩
  let b : Fin (L.width i + 4) := ⟨q,high⟩
  have eq := (WheelNeighborhood.corner_iff R (atPetal geo d degree i) geo.cyclic
    (profile i) (by omega) a b).mp (by
      change Corner R _ (point geo d degree i p) (point geo d degree i q)
      rwa [h,t])
  have e : q = (p+1) % (L.width i + 4) := congrArg Fin.val eq
  have lt : p+1 < L.width i + 4 := by
    by_contra! no
    rw [show p+1 = L.width i + 4 by omega,Nat.mod_self] at e
    omega
  rw [Nat.mod_eq_of_lt lt] at e
  let r := L.width i + 3 - q
  refine ⟨L.slot i r,?_,?_⟩
  · rw [L.read geo d degree profile ord _ _ (by unfold r; omega),
      show L.width i + 3 - r = q by unfold r; omega,t]
  rw [← step,L.read geo d degree profile ord _ _ (by unfold r; omega),
    show L.width i + 3 - (r+1) = p by unfold r; omega,h]

end Layout
end
end FourColor.Augment.Local.Port.Wheel
