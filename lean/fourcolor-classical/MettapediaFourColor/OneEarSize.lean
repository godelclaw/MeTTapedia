import MettapediaFourColor.HeptagonalShell
import MettapediaFourColor.FewEarSize

/-! The two known sixes lie on the core link. The forced six
outside it raises the mixed one-ear threshold by a full vertex. -/

namespace FourColor.OneEarSize

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply
open CurvatureSixStarSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E)

private theorem reindex {U : Type} {G : SimpleGraph U} (rot : SimpleGraphDartRotation.Data G)
    (d : G.Dart) (m : ℕ) (one : m = 1)
    (pure : ∀ i j : Fin (m + 6), G.Adj (WheelNeighborhood.neighbor rot d i)
      (WheelNeighborhood.neighbor rot d j) → j = i - 1 ∨ j = i + 1) :
    ∀ i j : Fin 7, G.Adj (WheelNeighborhood.neighbor rot d i)
      (WheelNeighborhood.neighbor rot d j) → j = i - 1 ∨ j = i + 1 := by
  subst m
  exact pure

theorem lower (core : V) (geometry : Geometry R)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (terminal : NativeFewEarFrontier.Residual R core) :
    96 ≤ Nat.card R.D := by
  by_cases one : (threes R core).card = 1
  · obtain ⟨F,ord,v,w,av,aw,vw,hv,hw⟩ := terminal.child
    obtain ⟨rot,d,sph,src,deg,pure,_⟩ := ord
    let G := rotationPrimalGraph F.map
    let faithful := SourceJointEarAbsorption.simple R (threes R core) F terminal.front.simple
    have compare (x : F.Vertex) : G.degree x = degree F.map x :=
      (G.degree_instance_independent x _ _).trans (NativeSimpleRealization.degree F.map faithful x)
    have profile (x : F.Vertex) (away : x ≠ d.fst) : G.degree x = 5 ∨ G.degree x = 6 := by
      rw [compare]
      exact NativeTightEarBatch.outside_degrees R core geometry terminal.front.degrees remote
        terminal.front.isolated terminal.front.noShared F x (fun eq => away (eq.trans src.symm))
    rw [one] at deg
    have rim := reindex rot d _ one pure
    obtain ⟨a,b,_,_,bc,out,six⟩ := HeptagonalShell.second_six rot sph d deg profile rim
    rw [← src] at av aw
    have bv : b ≠ v := fun eq => out (eq.symm ▸ av)
    have bw : b ≠ w := fun eq => out (eq.symm ▸ aw)
    have h5 : (fives G).card = 13 := HeptagonalShell.thirteen rot sph d deg profile
    have absent (x : F.Vertex) (h : G.degree x ≠ 5) : x ∉ fives G := by simp [fives,h]
    have nc := absent d.fst (by rw [deg]; decide)
    have nv := absent v (by rw [compare,hv]; decide)
    have nw := absent w (by rw [compare,hw]; decide)
    have nb := absent b (by rw [six]; decide)
    have n : 17 ≤ Fintype.card F.Vertex := by
      have count := Finset.card_le_univ (insert d.fst (insert b (insert v (insert w (fives G)))))
      simpa [av.ne,aw.ne,bc.symm,bv,bw,vw,nc,nv,nw,nb,h5] using count
    have eq := FewEarSize.darts F.map F.geometry
    have count := F.dart_count
    simp only [Nat.card_eq_fintype_card] at eq ⊢
    omega
  · have cases := NativeFanSaturatedFrontier.remaining_cases R core geometry
      terminal.saturated.le terminal.front
    have := (FewEarSize.lower R core geometry remote terminal).1
    omega

end
end FourColor.OneEarSize
