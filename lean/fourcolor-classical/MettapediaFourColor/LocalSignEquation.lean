import MettapediaFourColor.LocalSignChart

/-!
# One sign constraint for all contacts, without a prescribed embedding
-/
namespace FourColor.Augment.Local.Sign
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (g : Geometry G)


/-- The order-independent test with its global parity condition.
The same vertex labels must work simultaneously for all the openings. -/
def Chart.Fits (A : Chart G) : Prop :=
  ∃ t : V → Quarter, (∀ v, t v + t v = 0) ∧
    ∀ x y f, Single G x y f → A.score f = (∑ i, t i) + t x + t y

theorem sum_tips (r : V → Bool) : (∑ i, tip (G := G) r i) = base (G := G) r := by
  unfold base tip
  rw [sum_comm]
  simp

include sph g in
theorem fits (A : Chart G) : A.Fits := by
  let r := A.reversals D
  refine ⟨tip (G := G) r,tip_twice r,fun x y f h => ?_⟩
  rw [sum_tips,in_chart D sph g A h.sum,gauge D g h (genuine D sph g),single D sph g h,zero_add]

omit [DecidableEq V] in
/-- A graph with two incompatible openings at even one edge fails this test. -/
theorem Chart.Fits.uniform {A : Chart G} (h : A.Fits) {x y : V}
    {f k : Sym2 V → Ink} (a : Single G x y f) (b : Single G x y k) :
    A.score f = A.score k := by
  obtain ⟨_,_,p⟩ := h
  exact (p _ _ _ a).trans (p _ _ _ b).symm

omit [DecidableEq V] in
/-- Two openings at each vertex cancel its label. Using an even number
of openings cancels the global label too. Paths need not be disjoint. -/
theorem paired {A : Chart G} (h : A.Fits)
    {I : Type} [Fintype I] (x y : I → V) (f : I → Sym2 V → Ink)
    (openings : ∀ i, Single G (x i) (y i) (f i)) (even : Even (Fintype.card I))
    (cycles : ∃ σ : Equiv.Perm I, ∀ i, y i = x (σ i)) :
    ∑ i, A.score (f i) = 0 := by
  obtain ⟨t,order,law⟩ := h
  obtain ⟨σ,c⟩ := cycles
  simp_rw [fun i => law _ _ _ (openings i),c]
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp σ (fun i => t (x i)),Finset.sum_const,
    card_univ,add_assoc,← sum_add_distrib]
  obtain ⟨n,hn⟩ := even
  rw [hn,add_smul,← smul_add,← sum_add_distrib]
  simp [order]

end
end FourColor.Augment.Local.Sign
