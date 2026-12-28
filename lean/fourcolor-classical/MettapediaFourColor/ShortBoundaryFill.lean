import MettapediaFourColor.ShortBoundaryFive

/-!
# At most five boundary edges enclose a small set of faces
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

/-- Pentagons left after reduction have a common fifth-degree neighbour. -/
def Capped (G : SimpleGraph V) : Prop :=
  ∀ C : cycleGraph 5 ↪g G, ∃ v, G.degree v = 5 ∧ ∀ i, G.Adj v (C i)

include sphere in
theorem caps_stars (core : Core G) (ih : StarSmaller G) (no : ¬ G.Colorable 4) : Capped G := by
  intro C
  by_contra unfilled
  refine no (FiveCycleChoice.pentagon rotation sphere C (fun v =>
    (core.2.2.1 v).trans_eq (G.degree_instance_independent v _ _)) ih ?_)
  rintro ⟨v,five,s⟩
  exact unfilled ⟨v,(G.degree_instance_independent v _ _).trans five,s⟩

include sphere in
theorem caps_edges (core : Core G) (ih : EdgeSmaller G) (no : ¬ G.Colorable 4) : Capped G :=
  caps_stars rotation sphere core ih.with_stars no

include sphere in
theorem caps (core : Core G) (ih : Smaller G) (no : ¬ G.Colorable 4) : Capped G :=
  caps_edges rotation sphere core ih.with_edges no

def budget (n : ℕ) := if n ≤ 4 then n-2 else 5

theorem Filled.weaken {h : G.edgeSet → F2} {m n : ℕ} (a : Filled rotation h m) (b : m ≤ n) :
    Filled rotation h n := by
  obtain ⟨p,s,value,count,zero⟩ := a
  exact ⟨p,s,value,count.trans b,zero⟩

include sphere in
theorem straight_filling (core : Core G) (cap : Capped G)
    {h : G.edgeSet → F2} (cycle : h ∈ f2CycleSpace G)
    (short : (trace h).card ≤ 5) (straight : ¬ Bend G h)
    {a b : V} (ab : s(a, b) ∈ trace h) : Filled rotation h (budget (trace h).card) := by
  obtain ⟨c,d,e,bc,cd,de,ea,ac,bd,ce,da,eb⟩ := ring core cycle short straight ab
  obtain ⟨n,value⟩ := exact_ring short ab bc cd de ea ac bd ce da eb
  obtain ⟨C,c0,c1,c2,c3,c4⟩ := induced_five (valid ab) (valid bc) (valid cd) (valid de) (valid ea)
    (apart straight ab bc) (apart straight bc cd) (apart straight cd de)
    (apart straight de ea) (apart straight ea ab)
  obtain ⟨v,_,hit⟩ := cap C
  rw [n,value]
  exact fan rotation sphere core (valid ab) (valid bc) (valid cd) (valid de) (valid ea)
    (c0 ▸ hit 0) (c1 ▸ hit 1) (c2 ▸ hit 2) (c3 ▸ hit 3) (c4 ▸ hit 4)

include sphere in
theorem fill_short (core : Core G) (cap : Capped G) (n : ℕ) (short : n ≤ 5)
    (h : G.edgeSet → F2) (cycle : h ∈ f2CycleSpace G)
    (size : (trace h).card = n) : Filled rotation h (budget n) := by
  induction n using Nat.strong_induction_on generalizing h
  rename_i n ih
  by_cases zero : h = 0
  · exact ⟨0,∅,(map_zero _).trans zero.symm,by simp,fun _ _ => rfl⟩
  obtain ⟨⟨w,ok⟩,active⟩ := Function.ne_iff.mp zero
  have large := three_le_of_cycleSpace h cycle ⟨w,ok⟩ active
  rw [← trace_card,size] at large
  by_cases bend : Bend G h
  · obtain ⟨t,tcyc,lt,glue⟩ := peel_filled rotation sphere core bend cycle
    rw [size] at lt
    have result := glue _ (ih _ lt (lt.le.trans short) t tcyc rfl)
    apply result.weaken rotation
    unfold budget
    split_ifs <;> omega
  rw [← size]
  induction w using Sym2.inductionOn with
  | _ a b =>
    exact straight_filling rotation sphere core cap cycle (size.trans_le short) bend
      (a := a) (b := b) ((on_edge _ ⟨s(a, b),ok⟩).mpr active)

end
end FourColor.ShortBoundary
