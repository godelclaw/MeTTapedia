import MettapediaFourColor.LocalPortSlopeLaw
import MettapediaFourColor.LocalPortTripleNetwork

/-!
# Strict growth on a network of overlapping two-hexagon steps
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts PlanarCuts.Measure
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {x y h r s : V} {b : Fin 7 → V}

open Triple (dart rate Lead Blocked Feeds)

variable [G.LocallyFinite] {S : V → Prop} {P : (V → Ink) → Prop} {e a : G.Dart}

/-- A directed step from hy through hj to ju. Both ends can be
extended by non-decreasing comparisons on the same exterior. -/
inductive Step (R : Data G) (S : V → Prop) : G.Dart → G.Dart → Prop
  | along {x y h r s : V} {b : Fin 7 → V} {e a : G.Dart}
      (f : Rows R x y h b r s) (sx : S x) (sy : S y) (sh : S h) (sj : S (b 4)) :
      Lead R S e (dart (f.core.c.spoke 1)) →
      Lead R S (dart (f.cap.spoke 1)) a → Step R S e a

/-- Each opening can choose its own continuation. With a branching
comparison, both outputs belong to the network. -/
def Returns (R : Data G) (S : V → Prop) (A : Finset G.Dart) :=
  ∀ i ∈ A, (∃ j ∈ A, Step R S i j) ∨ ∃ j ∈ A, ∃ k ∈ A, Feeds R S i j k

section Count
variable [Fintype V] [DecidableEq V]

theorem Step.increase (step : Step R S e a) (cuts : Disks R) (blocked : Blocked R S P)
    (pos : 0 < rate P e) : rate P e < rate P a := by
  cases step with
  | along f sx sy sh sj left right =>
    have inc := growth cuts blocked f sx sy sh sj
    have le := left.compare blocked
    exact lt_of_le_of_lt le ((inc.progress (pos.trans_le le)).trans_le (right.compare blocked))

theorem Returns.zero {A : Finset G.Dart} (net : Returns R S A) (cuts : Disks R)
    (blocked : Blocked R S P) (source : e ∈ A) : rate P e = 0 := by
  obtain ⟨i, hi, maximal⟩ := A.exists_max_image (rate P) ⟨e, source⟩
  have z := maximal e source
  have v : 0 ≤ rate P e := nonneg
  rcases net i hi with ⟨j, hj, t⟩|⟨j, hj, k, hk, f⟩
  · have u := maximal j hj
    exact le_antisymm (le_of_not_gt fun pos =>
      (t.increase cuts blocked (pos.trans_le z)).not_ge u) v
  have u := f.grow blocked
  have x := maximal j hj
  have y := maximal k hk
  omega

end Count

theorem Returns.repair [Finite V] {A : Finset G.Dart} {p : V → Ink}
    (net : Returns R S A) (cuts : Disks R) (atlas : Triple.Atlas R)
    (source : e ∈ A) (start : Defect G e.fst e.snd p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite V
  by_contra fail
  let P := Vertex.Route (erase G S) p
  have blocked : Blocked R S P := ⟨atlas, .orbit _ p, fun q path ok => fail ⟨q, path, ok⟩⟩
  have pos : 0 < rate P e := counted.mpr ⟨p, start, .refl⟩
  exact pos.ne (net.zero cuts blocked source).symm

theorem Step.repair [Finite V] {p : V → Ink} (t : Step R S e e) (cuts : Disks R)
    (atlas : Triple.Atlas R) (start : Defect G e.fst e.snd p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  classical
  have net : Returns R S {e} := by
    intro i hi
    rw [Finset.mem_singleton.mp hi]
    exact .inl ⟨e, Finset.mem_singleton_self _, t⟩
  exact net.repair cuts atlas (Finset.mem_singleton_self e) start


end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
