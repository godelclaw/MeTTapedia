import MettapediaFourColor.SourceRegionEuler

/-!
# A nonempty proper region has positive edge deficit

In a connected graph of maximum degree six, every nonempty proper vertex
region has strictly fewer than three edges per vertex. A path crossing
the region supplies a vertex whose induced degree is strictly below six.
-/
namespace FourColor.ProperSixRegionDensity

open SimpleGraph
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem degree_le (side : V → Prop) (v : {v | side v}) :
    (G.induce {v | side v}).degree v ≤ G.degree v.val := by
  classical
  let embed : (G.induce {v | side v}).neighborSet v → G.neighborSet v.val :=
    fun w => ⟨w.val.val,w.property⟩
  have injective : Function.Injective embed := by
    intro a b same
    exact Subtype.ext (Subtype.ext (congrArg (fun w : G.neighborSet v.val => w.val) same))
  simpa only [card_neighborSet_eq_degree] using
    Fintype.card_le_of_injective embed injective

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem degree_lt (side : V → Prop) (v : {v | side v})
    (w : V) (edge : G.Adj v.val w) (outside : ¬ side w) :
    (G.induce {v | side v}).degree v < G.degree v.val := by
  classical
  let embed : (G.induce {v | side v}).neighborSet v → G.neighborSet v.val :=
    fun w => ⟨w.val.val,w.property⟩
  have injective : Function.Injective embed := by
    intro a b same
    exact Subtype.ext (Subtype.ext (congrArg (fun w : G.neighborSet v.val => w.val) same))
  have missing : (⟨w,edge⟩ : G.neighborSet v.val) ∉ Set.range embed := by
    rintro ⟨a,same⟩
    have value : a.val.val = w := congrArg (fun z : G.neighborSet v.val => z.val) same
    exact outside (value ▸ a.val.property)
  simpa only [card_neighborSet_eq_degree] using
    Fintype.card_lt_of_injective_of_notMem embed injective missing

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem bound (connected : G.Connected) (upper : ∀ v, G.degree v ≤ 6)
    (side : V → Prop) (inside : Nonempty {v // side v})
    (outside : Nonempty {v // ¬ side v}) :
    Nat.card (G.induce {v | side v}).edgeSet < 3 * Nat.card {v // side v} := by
  classical
  obtain ⟨a⟩ := inside
  obtain ⟨b⟩ := outside
  have crossing : ∃ u, side u ∧ ∃ w, G.Adj u w ∧ ¬ side w := by
    by_contra absent
    have closed : ∀ u, side u → ∀ w, G.Adj u w → side w := by
      intro u member w edge
      by_contra off
      exact absent ⟨u,member,w,edge,off⟩
    have along {u v : V} (p : G.Walk u v) : side u → side v := by
      induction p with
      | nil => exact id
      | cons edge _ ih => exact fun member => ih (closed _ member _ edge)
    obtain ⟨p⟩ := connected a.val b.val
    exact b.property (along p a.property)
  obtain ⟨u,member,w,edge,off⟩ := crossing
  let H := G.induce {v | side v}
  have terms (v : {v | side v}) : H.degree v ≤ 6 :=
    (degree_le G side v).trans (upper v.val)
  have strict : H.degree ⟨u,member⟩ < 6 := (degree_lt G side ⟨u,member⟩ w edge off).trans_le
    (upper u)
  have sum := Finset.sum_lt_sum (s := Finset.univ) (fun v _ => terms v)
    ⟨⟨u,member⟩,Finset.mem_univ _,strict⟩
  have handshake : (∑ v : {v | side v}, H.degree v) = 2 * Fintype.card H.edgeSet := by
    have count := H.dart_card_eq_sum_degrees
    have edges := H.dart_card_eq_twice_card_edges
    rw [SimpleGraph.edgeFinset_card] at edges
    have same : (∑ v : {v | side v}, H.degree v) = Fintype.card H.Dart := by
      convert count.symm using 1
      exact Finset.sum_congr rfl (fun v _ => H.degree_instance_independent v _ _)
    exact same.trans edges
  rw [handshake] at sum
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at sum
  have vertices : Fintype.card ({v | side v} : Set V) = Nat.card {v // side v} := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.refl _)
  rw [vertices] at sum
  have edges : Fintype.card H.edgeSet = Nat.card (G.induce {v | side v}).edgeSet := by
    rw [← Nat.card_eq_fintype_card]
  rw [edges] at sum
  omega

end
end FourColor.ProperSixRegionDensity
