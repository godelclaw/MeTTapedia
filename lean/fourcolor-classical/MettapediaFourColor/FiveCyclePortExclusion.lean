import MettapediaFourColor.BalancedFivePorts

/-!
# A five-cycle cannot cross a matching cut with independent ports

Two crossings on a five-cycle either share a vertex or have adjacent
endpoints on one shore. Matching excludes the first case and joint port
independence excludes the second. The vertices and cut darts are actual
graph objects; no boundary colouring or repair choice is involved.
-/
namespace FourColor.FiveCyclePortExclusion

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24RotationCutDartDecomposition

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

private theorem short_gap : ∀ w : Fin 5 → Bool, w 0 ≠ w 1 →
    ∃ i : Fin 5, w i ≠ w (i + 1) ∧
      (w (i + 1) ≠ w ((i + 1) + 1) ∨ w ((i + 1) + 1) ≠ w (((i + 1) + 1) + 1)) := by
  decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (data : Data G)
  (cut : ExactSizedCyclicEdgeCut G 5)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem crossing_member {a b : V} (edge : G.Adj a b)
    (different : cut.side a ≠ cut.side b) :
    (⟨s(a,b),edge⟩ : G.edgeSet) ∈ cut.edgeCut := by
  apply (cut.hcut_eq _).mpr
  by_cases ha : cut.side a
  · have hb : ¬ cut.side b := fun hb => different (propext (iff_of_true ha hb))
    exact ⟨a,b,Sym2.mem_mk_left _ _,Sym2.mem_mk_right _ _,ha,hb⟩
  · have hb : cut.side b := by
      by_contra hb
      exact different (propext (iff_of_false ha hb))
    exact ⟨b,a,Sym2.mem_mk_right _ _,Sym2.mem_mk_left _ _,hb,ha⟩

variable (matching : ∀ e ∈ cut.edgeCut, ∀ f ∈ cut.edgeCut, ∀ v : V,
    v ∈ e.val → v ∈ f.val → e = f)
  (vertex : Fin 5 → V) (injective : Function.Injective vertex)
  (adjacent : ∀ i, G.Adj (vertex i) (vertex (i + 1)))

omit [Fintype V] [DecidableRel G.Adj] in
include matching injective adjacent in
private theorem no_consecutive (i : Fin 5)
    (first : cut.side (vertex i) ≠ cut.side (vertex (i + 1)))
    (second : cut.side (vertex (i + 1)) ≠ cut.side (vertex ((i + 1) + 1))) : False := by
  have eq := matching
    ⟨s(vertex i,vertex (i + 1)),adjacent i⟩ (crossing_member cut (adjacent i) first)
    ⟨s(vertex (i + 1),vertex ((i + 1) + 1)),adjacent (i + 1)⟩
      (crossing_member cut (adjacent (i + 1)) second)
    (vertex (i + 1)) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
  have ends := congrArg Subtype.val eq
  rcases Sym2.eq_iff.mp ends with direct | reverse
  · exact (adjacent i).ne direct.1
  · have different : i ≠ (i + 1) + 1 := by fin_cases i <;> decide
    exact different (injective reverse.1)

include matching injective adjacent in
theorem no_crossing
    (left : ∀ p q : BoundaryDart data.toRotationSystem cut.side,
      ¬ G.Adj p.val.val.fst q.val.val.fst)
    (right : ∀ p q : BoundaryDart data.toRotationSystem (fun v => ¬ cut.side v),
      ¬ G.Adj p.val.val.fst q.val.val.fst)
    (different : cut.side (vertex 0) ≠ cut.side (vertex 1)) : False := by
  let w : Fin 5 → Bool := fun i => decide (cut.side (vertex i))
  have mixed : w 0 ≠ w 1 := by
    by_cases ha : cut.side (vertex 0) <;> by_cases hb : cut.side (vertex 1) <;>
      simp_all [w]
  obtain ⟨i,first,gap⟩ := short_gap w mixed
  have crossing (j : Fin 5) (change : w j ≠ w (j + 1)) :
      cut.side (vertex j) ≠ cut.side (vertex (j + 1)) := by
    intro same
    apply change
    dsimp only [w]
    rw [same]
  have ab := crossing i first
  rcases gap with second | second
  · exact no_consecutive cut matching vertex injective adjacent i ab (crossing (i + 1) second)
  have cd := crossing ((i + 1) + 1) second
  by_cases bc : cut.side (vertex (i + 1)) ≠ cut.side (vertex ((i + 1) + 1))
  · exact no_consecutive cut matching vertex injective adjacent i ab bc
  have same : cut.side (vertex (i + 1)) = cut.side (vertex ((i + 1) + 1)) := not_ne_iff.mp bc
  by_cases inside : cut.side (vertex (i + 1))
  · have nextInside : cut.side (vertex ((i + 1) + 1)) := same ▸ inside
    have beforeOutside : ¬ cut.side (vertex i) :=
      fun yes => ab (propext (iff_of_true yes inside))
    have afterOutside : ¬ cut.side (vertex (((i + 1) + 1) + 1)) :=
      fun yes => cd (propext (iff_of_true nextInside yes))
    let p : BoundaryDart data.toRotationSystem cut.side :=
      ⟨⟨⟨(vertex (i + 1),vertex i),(adjacent i).symm⟩,inside⟩,beforeOutside⟩
    let q : BoundaryDart data.toRotationSystem cut.side :=
      ⟨⟨⟨(vertex ((i + 1) + 1),vertex (((i + 1) + 1) + 1)),adjacent ((i + 1) + 1)⟩,
        nextInside⟩,afterOutside⟩
    exact left p q (adjacent (i + 1))
  · have nextOutside : ¬ cut.side (vertex ((i + 1) + 1)) := same ▸ inside
    have beforeInside : cut.side (vertex i) := by
      by_contra no
      exact ab (propext (iff_of_false no inside))
    have afterInside : cut.side (vertex (((i + 1) + 1) + 1)) := by
      by_contra no
      exact cd (propext (iff_of_false nextOutside no))
    let p : BoundaryDart data.toRotationSystem (fun v => ¬ cut.side v) :=
      ⟨⟨⟨(vertex (i + 1),vertex i),(adjacent i).symm⟩,inside⟩,not_not_intro beforeInside⟩
    let q : BoundaryDart data.toRotationSystem (fun v => ¬ cut.side v) :=
      ⟨⟨⟨(vertex ((i + 1) + 1),vertex (((i + 1) + 1) + 1)),adjacent ((i + 1) + 1)⟩,
        nextOutside⟩,not_not_intro afterInside⟩
    exact right p q (adjacent (i + 1))

end
end FourColor.FiveCyclePortExclusion
