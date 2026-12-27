import MettapediaFourColor.ShortBoundaryPeel

/-!
# A short boundary without a facial turn walks around a pentagon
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

variable {h : G.edgeSet → F2}

omit [Fintype V] [DecidableEq V] in
theorem square {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (da : G.Adj d a) (ac : a ≠ c) (bd : b ≠ d)
    (x : ¬ G.Adj c a) (y : ¬ G.Adj d b) : Nonempty (cycleGraph 4 ↪g G) := by
  let p : Fin 4 → V := ![a,b,c,d]
  have ok : ∀ i j, G.Adj (p i) (p j) ↔ (cycleGraph 4).Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact iff_of_true ab (by decide)
      | exact iff_of_true bc (by decide)
      | exact iff_of_true cd (by decide)
      | exact iff_of_true da (by decide)
      | exact iff_of_true ab.symm (by decide)
      | exact iff_of_true bc.symm (by decide)
      | exact iff_of_true cd.symm (by decide)
      | exact iff_of_true da.symm (by decide)
      | exact iff_of_false x (by decide)
      | exact iff_of_false y (by decide)
      | exact iff_of_false (mt Adj.symm x) (by decide)
      | exact iff_of_false (mt Adj.symm y) (by decide)
      | exact iff_of_false (G.loopless.irrefl _) (by decide)
  refine ⟨{ toFun := p, inj' := ?_, map_rel_iff' := fun {i j} => ok i j }⟩
  intro i j eq
  by_contra diff
  have far : ¬ (cycleGraph 4).Adj i j := fun e => (ok i j |>.mpr e).ne eq
  have cases : ∀ u v : Fin 4, u ≠ v → ¬ (cycleGraph 4).Adj u v →
        (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by decide
  rcases cases i j diff far with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ac eq
  · exact ac eq.symm
  · exact bd eq
  exact bd eq.symm

omit [DecidableEq V] in
theorem apart (straight : ¬ Bend G h)
    {a b c : V} (ab : s(a, b) ∈ trace h) (bc : s(b, c) ∈ trace h) :
    ¬ G.Adj c a := fun e => straight ⟨a,b,c,ab,bc,e⟩

theorem distant (core : Core G) (straight : ¬ Bend G h)
    {a b c d : V} (ab : s(a, b) ∈ trace h) (bc : s(b, c) ∈ trace h)
    (cd : s(c, d) ∈ trace h) (ac : a ≠ c) (bd : b ≠ d) :
    ¬ G.Adj d a := by
  intro da
  exact core.2.1.false (square (valid ab) (valid bc) (valid cd) da ac bd
    (apart straight ab bc) (apart straight bc cd)).some

theorem ring (core : Core G) (cycle : h ∈ f2CycleSpace G)
    (short : (trace h).card ≤ 5) (straight : ¬ Bend G h)
    {a b : V} (ab : s(a, b) ∈ trace h) :
    ∃ c d e, s(b, c) ∈ trace h ∧ s(c, d) ∈ trace h ∧ s(d, e) ∈ trace h ∧
      s(e, a) ∈ trace h ∧ a ≠ c ∧ b ≠ d ∧ c ≠ e ∧ d ≠ a ∧ e ≠ b := by
  obtain ⟨c,bc,ac⟩ := turn cycle ab
  obtain ⟨d,cd,bd⟩ := turn cycle bc
  obtain ⟨e,de,ce⟩ := turn cycle cd
  obtain ⟨f,ef,df⟩ := turn cycle de
  have da : d ≠ a := fun eq => apart straight ab bc (eq ▸ (valid cd))
  have eb : e ≠ b := fun eq => apart straight bc cd (eq ▸ (valid de))
  have ea : e ≠ a := fun eq => distant core straight ab bc cd ac bd (eq ▸ valid de)
  have fc : f ≠ c := fun eq => apart straight cd de (eq ▸ valid ef)
  have fb : f ≠ b := fun eq => distant core straight bc cd de bd ce (eq ▸ valid ef)
  refine ⟨c,d,e,bc,cd,de,?_,ac,bd,ce,da,eb⟩
  by_cases same : f = a
  · exact same ▸ ef
  obtain ⟨g,fg,eg⟩ := turn cycle ef
  let t : Finset (Sym2 V) := {s(a, b),s(b, c),s(c, d),s(d, e),s(e, f),s(f, g)}
  have sub : t ⊆ trace h := by
    intro w hw
    simp only [t,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have no := (Finset.card_le_card sub).trans short
  have count : t.card = 6 := by
    have := (valid ab).ne
    have := (valid bc).ne
    have := (valid cd).ne
    have := (valid de).ne
    have := (valid ef).ne
    simp (disch := (simp only [Finset.mem_insert,Finset.mem_singleton,Sym2.eq_iff]; grind))
      only [t,Finset.card_insert_of_notMem,Finset.card_singleton]
  omega

end
end FourColor.ShortBoundary
