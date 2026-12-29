import MettapediaFourColor.LocalPortDeploy
import MettapediaFourColor.StraightEraseFill

/-!
# Installing a wheel rim with its hub still open

All spokes are installed in the same exterior colouring. Additional
vacancies may be kept open while doing so. This construction works
for any layout, with no bound on the number of spokes.
-/
namespace FourColor.Augment.Local.Port.Wheel.Layout
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
variable {n k : ℕ} [NeZero k]

abbrev Rim (L : Layout n k) (w : Word k) (x : Word (n + 5)) :=
  ∀ i : Index n, x i ≠ x (i+1) ∧
    ∀ t : Fin (L.width i + 1), x i ≠ w (L.slot i t.val)

variable {V : Type} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (d : G.Dart) (degree : G.degree d.fst = n + 5)
  (L : Layout n k) (profile : ∀ i : Index n, G.degree (petal R d (-i)) = L.width i + 4)
  (ord : L.Ordered)

theorem installRim {q : V → Ink} {S : V → Prop} {x : Word (n + 5)}
    (ok : Vertex.Proper (Moment.erase G (fun i => i ∈ core G d.fst ∨ S i)) q)
    (ready : L.Rim (q ∘ L.z geo d degree profile ord) x) :
    ∃ r, Vertex.Route (Moment.erase G (fun i => i ∈ core G d.fst ∨ S i)) q r ∧
      Vertex.Proper (Moment.erase G (fun i => i = d.fst ∨ S i)) r ∧
      (∀ i : Index n, r (petal R d (-i)) = x i) ∧
      ∀ v ∉ core G d.fst, r v = q v := by
  classical
  let y (i : Index n) := petal R d (-i)
  let r (v : V) := if h : ∃ i, y i = v then x h.choose else q v
  have keep (v) (m : v ∉ core G d.fst) : r v = q v := by
    unfold r
    split
    case isFalse => rfl
    rename_i h
    exfalso
    obtain ⟨i,rfl⟩ := h
    exact m (.inr (petal_adjacent R d _))
  have read (i) : r (y i) = x i := by
    have a : ∃ j, y j = y i := ⟨i,rfl⟩
    unfold r
    split
    · exact congrArg x (neg_injective
        (petal_injective R d geo.cyclic degree a.choose_spec))
    contradiction
  have one (i) {v} (h : G.Adj (y i) v) (off : v ≠ d.fst) : r (y i) ≠ r v := by
    rw [read]
    by_cases b : G.Adj d.fst v
    · obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic degree b
      have c : r (WheelNeighborhood.neighbor R d j) = x (-j) := by
        have eq := read (-j)
        rw [show y (-j) = petal R d j by unfold y; rw [neg_neg]] at eq
        exact eq
      rw [c]
      rcases (petal_edge_iff R d geo.cyclic degree geo.triangular geo.triangle_facial
        (-i) j).mp h with f|f
      · have e := (ready (-j)).1
        rw [show -j + 1 = i by rw [f]; abel] at e
        exact e.symm
      rw [show -j = i + 1 by rw [show j = -i-1 from eq_sub_of_add_eq f.symm]; abel]
      exact (ready i).1
    have m : v ∉ core G d.fst := not_or.mpr ⟨off,b⟩
    rw [keep _ m]
    obtain ⟨j,e⟩ := L.seen geo d degree profile ord i h m
    have t := (ready i).2 j
    rw [Function.comp_apply,e] at t
    exact t
  refine ⟨r,Straight.Surround.fill_erased (fun i e => keep i (not_or.mp e).1),?_,read,keep⟩
  intro v w h
  obtain ⟨a,b,e⟩ := h
  obtain ⟨af,as⟩ := not_or.mp a
  obtain ⟨bf,bs⟩ := not_or.mp b
  by_cases hv : G.Adj d.fst v
  · obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic degree hv
    have f : y (-j) = WheelNeighborhood.neighbor R d j := by
      unfold y
      rw [neg_neg]
      rfl
    rw [← f] at e ⊢
    exact one _ e bf
  by_cases hw : G.Adj d.fst w
  · obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic degree hw
    have f : y (-j) = WheelNeighborhood.neighbor R d j := by
      unfold y
      rw [neg_neg]
      rfl
    rw [← f] at e ⊢
    exact (one _ e.symm af).symm
  have ov : v ∉ core G d.fst := not_or.mpr ⟨af,hv⟩
  have ow : w ∉ core G d.fst := not_or.mpr ⟨bf,hw⟩
  rw [keep _ ov,keep _ ow]
  exact ok ⟨not_or.mpr ⟨ov,as⟩,not_or.mpr ⟨ow,bs⟩,e⟩

end
end FourColor.Augment.Local.Port.Wheel.Layout
