import MettapediaFourColor.CylinderVertexStars

/-!
# Spherical geometry of arbitrary-length capped cylinders

The native rotations have one cycle per vertex. Vertical columns connect
both caps, and the triangular face counts give Euler characteristic two.
-/

namespace FourColor.CylinderDarts
open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) (c : Perm I)
  (root : I) (noFixed : ∀ i, c i ≠ i)

theorem star_sameCycle {n : ℕ} (star : Fin (n+2) → Dart k I)
    (step : ∀ p, rho k c (star p) = star (p+1)) (p q : Fin (n+2)) :
    (rho k c).SameCycle (star p) (star q) := by
  apply BipyramidDarts.sameCycle_intertwine (finRotate (n+2)) (rho k c) star
  · intro x
    simpa only [finRotate_apply] using step x
  · exact isCycle_finRotate.sameCycle (by simp) (by simp)

theorem row_sameCycle (r : Row k) (i : I) (a b : Dart k I)
    (ha : source k c a = .inl (r,i)) (hb : source k c b = .inl (r,i)) :
    (rho k c).SameCycle a b := by
  by_cases last : r = Fin.last (k+1)
  · subst r
    obtain ⟨p,rfl⟩ := (bottom_source_iff k c i a).mp ha
    obtain ⟨q,rfl⟩ := (bottom_source_iff k c i b).mp hb
    exact star_sameCycle k c _ (bottomStar_step k c i) p q
  · by_cases zero : r = 0
    · subst r
      obtain ⟨p,rfl⟩ := (top_source_iff k c i a).mp ha
      obtain ⟨q,rfl⟩ := (top_source_iff k c i b).mp hb
      exact star_sameCycle k c _ (topStar_step k c i) p q
    · have bound := r.isLt
      have lastval : r.val ≠ k+1 := fun h => last (Fin.ext h)
      let s : Band k := ⟨r.val,by omega⟩
      have pos : s.val ≠ 0 := fun h => zero (Fin.ext h)
      have equal : lower s = r := Fin.ext rfl
      rw [← equal] at ha hb
      obtain ⟨p,rfl⟩ := (inner_source_iff k c s pos i a).mp ha
      obtain ⟨q,rfl⟩ := (inner_source_iff k c s pos i b).mp hb
      exact star_sameCycle k c _ (innerStar_step k c s pos i) p q

theorem pole_source_iff (pole : Bool) (d : Dart k I) :
    source k c d = .inr pole ↔ ∃ i, d = ((.inl pole,0),i) := by
  rcases d with ⟨⟨kind,p⟩,j⟩
  rcases kind with cap | ⟨side,r⟩
  · cases pole <;> cases cap <;> fin_cases p <;> simp [source]
  · cases side <;> fin_cases p <;> simp [source]

theorem cyclic (rim : ∀ i j, c.SameCycle i j) :
    VertexRotationCyclic (system k c root noFixed) := by
  intro a b same
  change source k c a = source k c b at same
  cases eq : source k c a with
  | inl v =>
    exact row_sameCycle k c v.1 v.2 a b eq (same.symm.trans eq)
  | inr pole =>
    obtain ⟨i,ea⟩ := (pole_source_iff k c pole a).mp eq
    obtain ⟨j,eb⟩ := (pole_source_iff k c pole b).mp (same.symm.trans eq)
    subst a b
    cases pole
    · exact BipyramidDarts.sameCycle_intertwine c.symm (rho k c)
        (fun i => ((.inl false,0),i))
        (fun _ => by simp [rho,phi,alpha,face,flip]) ((sameCycle_inv).mpr (rim i j))
    · exact BipyramidDarts.sameCycle_intertwine c (rho k c)
        (fun i => ((.inl true,0),i))
        (fun _ => by simp [rho,phi,alpha,face,flip]) (rim i j)

theorem connected : (rotationPrimalGraph (system k c root noFixed)).Connected := by
  let R := system k c root noFixed
  have north (i : I) : (rotationPrimalGraph R).Adj (.inr false) (.inl (0,i)) :=
    ⟨((.inl false,0),i),rfl,by simp [R,system,raw,alpha,flip,source]⟩
  have south (i : I) : (rotationPrimalGraph R).Adj (.inr true) (.inl (Fin.last (k+1),i)) :=
    ⟨((.inl true,0),c.symm i),rfl,by simp [R,system,raw,alpha,flip,source]⟩
  have vertical (r : Band k) (i : I) :
      (rotationPrimalGraph R).Adj (.inl (r.castSucc,i)) (.inl (r.succ,i)) :=
    ⟨((.inr (false,r),1),i),rfl,by simp [R,system,raw,alpha,flip,source,upper]⟩
  have rowReach (r : Row k) (i : I) : (rotationPrimalGraph R).Reachable (.inr false) (.inl (r,i)) := by
    induction r using Fin.induction with
    | zero => exact (north i).reachable
    | succ r ih => exact ih.trans (vertical r i).reachable
  have reaches (v : Vertex k I) : (rotationPrimalGraph R).Reachable (.inr false) v := by
    rcases v with ⟨r,i⟩ | pole
    · exact rowReach r i
    · cases pole
      · exact .rfl
      · exact (rowReach (Fin.last (k+1)) root).trans (south root).reachable.symm
  exact ⟨fun u v => (reaches u).symm.trans (reaches v)⟩

theorem triangles : ∀ f : OrbitFace (system k c root noFixed),
    (orbitFaceDarts (system k c root noFixed) f).card = 3 := by
  apply EulerianDartGeometry.triangles_of_cube
  intro d
  simpa only [native_face] using face_cube k d

theorem dart_count : Fintype.card (system k c root noFixed).D = 6*(k+2)*Fintype.card I := by
  change Fintype.card (Dart k I) = _
  simp only [Dart,Kind,Band,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
  ring

theorem geometry (rim : ∀ i j, c.SameCycle i j) :
    EulerianSphere.Geometry (system k c root noFixed) := by
  let R := system k c root noFixed
  refine ⟨connected k c root noFixed,cyclic k c root noFixed rim,?_,triangles k c root noFixed⟩
  have darts := dart_count k c root noFixed
  have edges := R.card_darts_eq_twice_card_edges
  rw [darts] at edges
  have faces := sum_card_orbitFaceDarts_eq_card_darts R
  have each : ∀ f : OrbitFace R, (orbitFaceDarts R f).card = 3 := triangles k c root noFixed
  simp_rw [each] at faces
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,darts] at faces
  change (Fintype.card ((Row k × I) ⊕ Bool) : ℤ) - _ + _ = 2
  simp only [Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  dsimp only [R] at edges faces
  nlinarith

end
end FourColor.CylinderDarts
