import MettapediaFourColor.QuotientExteriorOrbits
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mettapedia.GraphTheory.OrbitCountSplitting

/-!
# Vertex and edge partitions for a single collapsed fibre

All other label fibres are singletons. The vertex partition and the
two-darts-per-edge law give the quotient counts directly, including
parallel surviving edges. No recognition or colouring check is involved.
-/

namespace FourColor.QuotientRegionCounts

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap

noncomputable section

variable {V W : Type*} (q : V → W) (center : W)
  (single : ∀ {u v}, q u ≠ center → q u = q v → u = v)

def outsideEquiv (onto : Function.Surjective q) :
    {v // q v ≠ center} ≃ {w // w ≠ center} :=
  Equiv.ofBijective (fun v => ⟨q v.val, v.property⟩)
    ⟨fun a b eq => Subtype.ext (single a.property (congrArg Subtype.val eq)), by
      rintro ⟨w, hw⟩
      obtain ⟨v, hv⟩ := onto w
      exact ⟨⟨v, hv ▸ hw⟩, Subtype.ext hv⟩⟩

include single in
theorem vertex_count [Finite V] [Finite W] (onto : Function.Surjective q) :
    Nat.card W + Nat.card {v // q v = center} = Nat.card V + 1 := by
  classical
  have vertices := Nat.card_congr (Equiv.sumCompl (fun v => q v = center))
  have labels := Nat.card_congr (Equiv.sumCompl (fun w : W => w = center))
  have others := Nat.card_congr (outsideEquiv q center single onto)
  have point : Nat.card {w : W // w = center} = 1 := by
    apply Nat.card_eq_one_iff_unique.mpr
    exact ⟨⟨fun a b => Subtype.ext (a.property.trans b.property.symm)⟩, ⟨⟨center, rfl⟩⟩⟩
  simp only [Nat.card_sum, ne_eq] at vertices labels others point ⊢
  omega

variable {G : SimpleGraph V}

include single in
theorem not_kept_iff (d : G.Dart) : ¬ QuotientDartGeometry.keep q d ↔
    q d.fst = center ∧ q d.snd = center := by
  constructor
  · intro h
    have same : q d.fst = q d.snd := not_ne_iff.mp h
    have erased : q d.fst = center := by
      by_contra live
      exact d.adj.ne (single live same)
    exact ⟨erased, same.symm.trans erased⟩
  · rintro ⟨left, right⟩ kept
    exact kept (left.trans right.symm)

def removedDartEquiv : {d : G.Dart // ¬ QuotientDartGeometry.keep q d} ≃
    (G.induce {v | q v = center}).Dart where
  toFun d :=
    ⟨(⟨d.val.fst, ((not_kept_iff q center single d.val).mp d.property).1⟩,
      ⟨d.val.snd, ((not_kept_iff q center single d.val).mp d.property).2⟩), d.val.adj⟩
  invFun d := ⟨⟨(d.fst.val, d.snd.val), d.adj⟩, by
    intro kept
    exact kept (d.fst.property.trans d.snd.property.symm)⟩
  left_inv d := by apply Subtype.ext; apply SimpleGraph.Dart.ext; rfl
  right_inv d := by apply SimpleGraph.Dart.ext; rfl

variable [Finite V] (rotation : Data G) (tri : Triangular rotation)

theorem original_node_count (cyclic : rotation.IsVertexwiseCyclic)
    (covered : Function.Surjective (fun d : G.Dart => d.fst)) :
    cycleCount (QuotientDartGeometry.original rotation).node = Nat.card V := by
  classical
  let : Fintype V := Fintype.ofFinite _
  apply Mettapedia.GraphTheory.OrbitCountSplitting.classCount_eq_card_of_completeInvariant
    (fun d : G.Dart => d.fst) _ covered
  intro a b
  change (rotation.vertexRotation⁻¹).SameCycle a b ↔ a.fst = b.fst
  rw [Equiv.Perm.sameCycle_inv]
  exact ⟨fun h => congr_of_sameCycle (F := fun e : G.Dart => e.fst)
      (fun e => rotation.vertexRotation_fst e) h,
    fun h => (cyclic a.fst).2 rfl h.symm⟩

include single in
/-- The surviving edge cycles and the induced edges of the collapsed
fibre partition the old edges, with all multiplicities retained. -/
theorem edge_count :
    cycleCount (QuotientDartGeometry.carrier rotation tri q).edge +
      Nat.card (G.induce {v | q v = center}).edgeSet =
      cycleCount (QuotientDartGeometry.original rotation).edge := by
  classical
  let : Fintype V := Fintype.ofFinite _
  have partition := Nat.card_congr
    (Equiv.sumCompl (QuotientDartGeometry.keep (G := G) q))
  simp only [Nat.card_sum] at partition
  have removed := Nat.card_congr (removedDartEquiv (G := G) q center single)
  have internal := (G.induce {v | q v = center}).dart_card_eq_twice_card_edges
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at internal
  have original := (QuotientDartGeometry.original_plain rotation).card_eq
  have retained := (QuotientDartGeometry.plain rotation tri q).card_eq
  omega

end
end FourColor.QuotientRegionCounts
