import MettapediaFourColor.ShortBoundaryRing

/-!
# A boundary without a facial turn is exactly the five rim edges
-/
namespace FourColor.ShortBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open IntrinsicCliqueAtoms FourCycleDescent NativeTriangularDual
open GoertzelV24FaceBoundaryLinearAlgebra GoertzelV24OrbitFaceCycleSpaceEquality
open GoertzelV24PrimalCycleSpace

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

local notation "R" => rotation.toRotationSystem

open SimpleCycleSupport

theorem exact_ring {h : G.edgeSet → F2} (short : (trace h).card ≤ 5)
    {a b c d e : V} (ab : s(a, b) ∈ trace h)
    (bc : s(b, c) ∈ trace h)
    (cd : s(c, d) ∈ trace h)
    (de : s(d, e) ∈ trace h)
    (ea : s(e, a) ∈ trace h)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (da : d ≠ a) (eb : e ≠ b) :
    (trace h).card = 5 ∧
    h = arc G a b + arc G b c + arc G c d + arc G d e + arc G e a := by
  let t : Finset (Sym2 V) := {s(a, b),s(b, c),s(c, d),s(d, e),s(e, a)}
  have sub : t ⊆ trace h := by
    intro w hw
    simp only [t,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl <;> assumption
  have := (valid ab).ne
  have := (valid bc).ne
  have := (valid cd).ne
  have := (valid de).ne
  have := (valid ea).ne
  have count : t.card = 5 := by
    simp (disch := (simp only [Finset.mem_insert,Finset.mem_singleton,Sym2.eq_iff]; grind))
      only [t,Finset.card_insert_of_notMem,Finset.card_singleton]
  have equal := Finset.eq_of_subset_of_card_le sub (short.trans_eq count.symm)
  refine ⟨equal ▸ count,?_⟩
  funext x
  have on := on_edge h x
  rw [← equal] at on
  simp only [t,Finset.mem_insert,Finset.mem_singleton] at on
  by_cases nz : h x ≠ 0
  · rw [binary _ nz]
    simp only [Pi.add_apply,arc]
    rcases on.mpr nz with w|w|w|w|w <;> rw [w] <;>
      simp (disch := (simp only [Sym2.eq_iff]; grind)) only [ite_eq_right,ite_true,
        zero_add,add_zero]
  have off := mt on.mp nz
  simp only [not_or] at off
  simp [Pi.add_apply,arc,not_not.mp nz,off]

omit [Fintype V] [DecidableEq V] in
theorem induced_five {a b c d e : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (ea : G.Adj e a)
    (nac : ¬ G.Adj c a) (nbd : ¬ G.Adj d b) (nce : ¬ G.Adj e c)
    (nda : ¬ G.Adj a d) (neb : ¬ G.Adj b e) :
    ∃ C : cycleGraph 5 ↪g G, C 0 = a ∧ C 1 = b ∧ C 2 = c ∧ C 3 = d ∧ C 4 = e := by
  let p : Fin 5 → V := ![a,b,c,d,e]
  have ok : ∀ i j, G.Adj (p i) (p j) ↔ (cycleGraph 5).Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact iff_of_true ab (by decide)
      | exact iff_of_true ab.symm (by decide)
      | exact iff_of_true bc (by decide)
      | exact iff_of_true bc.symm (by decide)
      | exact iff_of_true cd (by decide)
      | exact iff_of_true cd.symm (by decide)
      | exact iff_of_true de (by decide)
      | exact iff_of_true de.symm (by decide)
      | exact iff_of_true ea (by decide)
      | exact iff_of_true ea.symm (by decide)
      | exact iff_of_false nac (by decide)
      | exact iff_of_false (mt Adj.symm nac) (by decide)
      | exact iff_of_false nbd (by decide)
      | exact iff_of_false (mt Adj.symm nbd) (by decide)
      | exact iff_of_false nce (by decide)
      | exact iff_of_false (mt Adj.symm nce) (by decide)
      | exact iff_of_false nda (by decide)
      | exact iff_of_false (mt Adj.symm nda) (by decide)
      | exact iff_of_false neb (by decide)
      | exact iff_of_false (mt Adj.symm neb) (by decide)
      | exact iff_of_false (G.loopless.irrefl _) (by decide)
  refine ⟨{ toFun := p, inj' := ?_, map_rel_iff' := fun {i j} => ok i j },
    rfl,rfl,rfl,rfl,rfl⟩
  intro i j same
  have row : ∀ k, (cycleGraph 5).Adj i k ↔ (cycleGraph 5).Adj j k := by
    intro k
    rw [← ok,← ok,same]
  exact (by decide : ∀ i j, (∀ k, (cycleGraph 5).Adj i k ↔ (cycleGraph 5).Adj j k) →
    i = j) _ _ row

end
end FourColor.ShortBoundary
