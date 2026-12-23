import MettapediaFourColor.LocalPortRegionPath

/-!
# Counting the simultaneous contraction

Each deleted dart belongs to just one fibre, even if several
neighbours also contract. All darts on a lost face have a common
label. Bound those faces using the same single-region rank lemma
as for one wheel, summed over labels.
-/
namespace FourColor.Augment.Local.Port.Region
open Equiv Equiv.Perm SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap QuotientDartGeometry SingleClusterQuotient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24PlanarBondBoundaryOrder GoertzelV24RetainedSpliceFaceCount

variable {V W : Type} {G : SimpleGraph V} (R : Data G) (tri : Triangular R)
  (q : V → W)

def inner (G : SimpleGraph V) (q : V → W) :
    (Σ c, (G.induce (RegionOf q c)).Dart) ≃ {d : G.Dart // ¬ keep q d} :=
  Equiv.ofBijective (fun x =>
    ⟨⟨(x.2.fst.val,x.2.snd.val),x.2.adj⟩,not_ne_iff.mpr
      (Eq.trans x.2.fst.property (Eq.symm x.2.snd.property))⟩) (by
    constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩ same
      have first : a.fst.val = b.fst.val := congrArg (fun x => x.val.fst) same
      have last : a.snd.val = b.snd.val := congrArg (fun x => x.val.snd) same
      have eq : i = j := (show q a.fst.val = i from a.fst.property).symm.trans
        ((congrArg q first).trans b.fst.property)
      subst j
      apply congrArg (Sigma.mk i)
      apply SimpleGraph.Dart.ext
      exact Prod.ext (Subtype.ext first) (Subtype.ext last)
    · rintro ⟨d,h⟩
      exact ⟨⟨q d.fst,⟨(⟨d.fst,rfl⟩,⟨d.snd,(not_ne_iff.mp h).symm⟩),d.adj⟩⟩,rfl⟩)

abbrev Lost := NonHitOrbit (original R).face (keep q)

section Faces
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
theorem lost_in_one (f : Lost R q) :
    ∃ c, ¬ ∃ d : G.Dart, keep (one q c) d ∧ dartOrbitFace R.toRotationSystem d = f.val := by
  let root := f.val.out
  have rootFace : dartOrbitFace R.toRotationSystem root = f.val := Quotient.out_eq _
  let c := q root.fst
  refine ⟨c,(SingleClusterCarrier.removed_face_iff R (RegionOf q c) f.val).mpr
    ((mem_orbitFacesAllOnSide_iff _ _ _).mpr ?_)⟩
  intro d on_face
  apply quotient_inside
  have same : R.toRotationSystem.phi.SameCycle root d :=
    Quotient.exact (rootFace.trans ((mem_orbitFaceDarts_iff _ _ _).mp on_face).symm)
  have change (e : G.Dart) (here : R.toRotationSystem.phi.SameCycle root e) :
      (q e.fst = c) = (q (R.toRotationSystem.phi e).fst = c) := by
    have name : dartOrbitFace R.toRotationSystem e = f.val :=
      (Quotient.sound here).symm.trans rootFace
    have eq : q e.fst = q e.snd := not_ne_iff.mp (fun h => f.property ⟨e,h,name⟩)
    rw [show (R.toRotationSystem.phi e).fst = e.snd from R.vertexRotation_fst e.symm,eq]
  exact (predicate_eq_of_sameCycle_of_step_eq R.toRotationSystem.phi
    (fun e : G.Dart => q e.fst = c) root change same).mp rfl

def assign : Lost R q ↪ Σ c, SingleClusterCarrier.Removed R (RegionOf q c) where
  toFun f := ⟨(lost_in_one R q f).choose,⟨f.val,(lost_in_one R q f).choose_spec⟩⟩
  inj' _ _ same := Subtype.ext (congrArg (fun x => x.2.val) same)

end Faces

theorem edges [Fintype W] [Finite V] :
    cycleCount (carrier R tri q).edge + ∑ c, Nat.card (G.induce (RegionOf q c)).edgeSet =
      cycleCount (original R).edge := by
  classical
  let _ : Fintype V := Fintype.ofFinite _
  have all := Nat.card_congr (Equiv.sumCompl (keep (G := G) q))
  rw [Nat.card_sum,← Nat.card_congr (inner G q),Nat.card_sigma] at all
  have pair (c : W) : Nat.card (G.induce (RegionOf q c)).Dart =
      2 * Nat.card (G.induce (RegionOf q c)).edgeSet := by
    have h := (G.induce (RegionOf q c)).dart_card_eq_twice_card_edges
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card] at h
    exact h
  simp_rw [pair,← Finset.mul_sum] at all
  have before := (original_plain R).card_eq
  have after := (plain R tri q).card_eq
  omega

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (sph : SphericalSixStarSupply.Sphere G R) (reg : Disks G q)
include tri sph reg in
theorem ranks [Fintype W] :
    Nat.card (Lost R q) + Nat.card V ≤ (∑ c, Nat.card (G.induce (RegionOf q c)).edgeSet)
      + Nat.card W := by
  have one_bound (c : W) :
      Nat.card (SingleClusterCarrier.Removed R (RegionOf q c)) + Nat.card (RegionOf q c) ≤
        Nat.card (G.induce (RegionOf q c)).edgeSet + 1 := by
    have h := SingleClusterCarrier.rank R tri sph (RegionOf q c) (reg.inside c)
      (crossing q sph.connected reg c)
    rwa [SingleClusterCarrier.fibre_eq] at h
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun c _ => one_bound c)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at bound
  have vertices : Nat.card (Σ c, RegionOf q c) = Nat.card V :=
    Nat.card_congr (Equiv.sigmaFiberEquiv q)
  have faces := Nat.card_le_card_of_injective _ (assign R q).injective
  rw [Nat.card_sigma] at vertices faces
  rw [Nat.card_eq_fintype_card (α := W)]
  omega

include sph reg in
theorem balance [Finite W] :
    cycleCount (carrier R tri q).edge + 2 ≤ Nat.card W + cycleCount (carrier R tri q).face := by
  let _ : Fintype W := Fintype.ofFinite _
  have e := edges R tri q
  have b := ranks R tri q sph reg
  have s := JointWheelCarrierPlanar.original_euler R sph
  have f : cycleCount (carrier R tri q).face + Nat.card (Lost R q) =
      cycleCount (original R).face :=
    TriangleRestrictionFaceCount.cycle_count_balance
      (original R).face (triangular R tri) (keep q)
  omega

end
end FourColor.Augment.Local.Port.Region
