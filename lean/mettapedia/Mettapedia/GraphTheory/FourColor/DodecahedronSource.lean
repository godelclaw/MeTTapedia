import Mettapedia.GraphTheory.FourColor.GoertzelV24OrbitFaceCyclicOrder
import Mettapedia.GraphTheory.FourColor.CubicRotationByteCertificate
import Mettapedia.GraphTheory.FourColor.GoertzelV24BridgelessFaceTwoSided

/-! # The common dodecahedral rotation and its spherical realization -/

namespace Mettapedia.GraphTheory.FourColor.TwoCellCycleObstruction

open CubicRotationByteCertificate
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceCurvatureBulk
open GoertzelV24TwoEdgeCutMinimality

noncomputable section

def code : CubicRotationByteCertificate.Code 20 30 where
  neighbours := { size := 60, pages := fun _ => ByteArray.mk #[
      1,0,10,0,19,0,0,0,2,0,8,0,1,0,3,0,6,0,2,0,19,0,4,0,
      3,0,17,0,5,0,4,0,15,0,6,0,5,0,7,0,2,0,6,0,14,0,8,0,
      7,0,9,0,1,0,8,0,13,0,10,0,9,0,11,0,0,0,10,0,12,0,18,0,
      11,0,13,0,16,0,12,0,9,0,14,0,13,0,7,0,15,0,14,0,5,0,16,0,
      15,0,17,0,12,0,16,0,4,0,18,0,17,0,19,0,11,0,18,0,3,0,0,0] }
  mates := { size := 60, pages := fun _ => ByteArray.mk #[
      3,0,32,0,59,0,0,0,6,0,26,0,4,0,9,0,20,0,7,0,58,0,12,0,
      11,0,52,0,15,0,14,0,46,0,18,0,17,0,21,0,8,0,19,0,43,0,24,0,
      23,0,27,0,5,0,25,0,40,0,30,0,29,0,33,0,1,0,31,0,36,0,56,0,
      34,0,39,0,50,0,37,0,28,0,42,0,41,0,22,0,45,0,44,0,16,0,48,0,
      47,0,51,0,38,0,49,0,13,0,54,0,53,0,57,0,35,0,55,0,10,0,2,0] }
  edges := { size := 60, pages := fun _ => ByteArray.mk #[
      0,0,1,0,2,0,0,0,3,0,4,0,3,0,5,0,6,0,5,0,8,0,7,0,
      7,0,10,0,9,0,9,0,12,0,11,0,11,0,13,0,6,0,13,0,15,0,14,0,
      14,0,16,0,4,0,16,0,18,0,17,0,17,0,19,0,1,0,19,0,20,0,21,0,
      20,0,22,0,23,0,22,0,18,0,24,0,24,0,15,0,25,0,25,0,12,0,26,0,
      26,0,27,0,23,0,27,0,10,0,28,0,28,0,29,0,21,0,29,0,8,0,2,0] }
  representatives := { size := 30, pages := fun _ => ByteArray.mk #[
      0,0,1,0,2,0,4,0,5,0,7,0,8,0,11,0,10,0,14,0,13,0,17,0,
      16,0,19,0,23,0,22,0,25,0,29,0,28,0,31,0,34,0,35,0,37,0,38,0,
      41,0,44,0,47,0,49,0,53,0,55,0] }

theorem valid : code.Valid := by decide +kernel
abbrev source : RotationSystem.{0,0,0} (Fin 20) (Fin 30) := code.rotation valid
abbrev graph := rotationPrimalGraph source

instance : DecidableRel graph.Adj := fun v w =>
  inferInstanceAs (Decidable (∃ d : Position 20, d.1 = v ∧ (code.mate d).1 = w))

theorem source_cubic : source.IsCubic := code.cubic valid

theorem source_rotationCyclic : VertexRotationCyclic source := by
  rintro ⟨v,i⟩ ⟨w,j⟩ h
  change v = w at h
  subst w
  have h01 : source.rho.SameCycle (v,0) (v,1) :=
    ⟨1, by simp [CubicRotationByteCertificate.Code.rho]⟩
  have h12 : source.rho.SameCycle (v,1) (v,2) :=
    ⟨1, by simp [CubicRotationByteCertificate.Code.rho]⟩
  have h02 := h01.trans h12
  fin_cases i <;> fin_cases j <;> first
    | exact Equiv.Perm.SameCycle.refl _ _
    | exact h01 | exact h12 | exact h02
    | exact h01.symm | exact h12.symm | exact h02.symm

/-- Each vertex has three distinct outgoing neighbours. -/
theorem source_dart_unique (d e : source.D) (x : source.vertOf d = source.vertOf e)
    (y : source.vertOf (source.alpha d) = source.vertOf (source.alpha e)) : d = e := by
  have inj : ∀ (v : Fin 20) (i j : Fin 3),
      source.vertOf (source.alpha (v, i)) = source.vertOf (source.alpha (v, j)) → i = j := by
    decide +kernel
  rcases d with ⟨v,i⟩
  rcases e with ⟨w,j⟩
  change v = w at x
  subst w
  exact congrArg (fun k => (v,k)) (inj v i j y)

/-- Five steps return each dart, and one step moves it. Since five is
prime this determines the period without enumerating the orbit relation. -/
theorem source_face_length (d : source.D) : (source.faceOrbit d).card = 5 := by
  have round : ∀ x : source.D, (source.phi ^ 5) x = x ∧ source.phi x ≠ x := by
    decide +kernel
  have h := GoertzelV24OrbitFaceCyclicOrder.phi_isCycleOn_faceOrbit source d
  have div : (source.faceOrbit d).card ∣ 5 :=
    (h.pow_apply_eq (source.mem_faceOrbit_self d)).mp (round d).1
  refine ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp div).resolve_left ?_
  intro one
  have ret := h.pow_card_apply (source.mem_faceOrbit_self d)
  rw [one,pow_one] at ret
  exact (round d).2 ret

theorem source_face_count : Fintype.card (OrbitFace source) = 12 := by
  have size (f : OrbitFace source) : (orbitFaceDarts source f).card = 5 := by
    obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq source f
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit,source_face_length]
  have total := sum_card_orbitFaceDarts_eq_card_darts source
  simp only [size, Finset.sum_const, Finset.card_univ, smul_eq_mul] at total
  have darts : Fintype.card source.D = 60 := by decide +kernel
  rw [darts] at total
  omega

theorem source_spherical : OrbitSphericalCubicMapData source where
  cubic := source_cubic
  euler := by rw [source_face_count]; decide +kernel

theorem source_reachable (v : Fin 20) : graph.Reachable 0 v := by
  have r0 : graph.Reachable 0 0 := .rfl
  have h1 : graph.Adj 0 1 := by decide +kernel
  have r1 : graph.Reachable 0 1 := r0.trans h1.reachable
  have h10 : graph.Adj 0 10 := by decide +kernel
  have r10 : graph.Reachable 0 10 := r0.trans h10.reachable
  have h19 : graph.Adj 0 19 := by decide +kernel
  have r19 : graph.Reachable 0 19 := r0.trans h19.reachable
  have h2 : graph.Adj 1 2 := by decide +kernel
  have r2 : graph.Reachable 0 2 := r1.trans h2.reachable
  have h8 : graph.Adj 1 8 := by decide +kernel
  have r8 : graph.Reachable 0 8 := r1.trans h8.reachable
  have h9 : graph.Adj 10 9 := by decide +kernel
  have r9 : graph.Reachable 0 9 := r10.trans h9.reachable
  have h11 : graph.Adj 10 11 := by decide +kernel
  have r11 : graph.Reachable 0 11 := r10.trans h11.reachable
  have h3 : graph.Adj 19 3 := by decide +kernel
  have r3 : graph.Reachable 0 3 := r19.trans h3.reachable
  have h18 : graph.Adj 19 18 := by decide +kernel
  have r18 : graph.Reachable 0 18 := r19.trans h18.reachable
  have h6 : graph.Adj 2 6 := by decide +kernel
  have r6 : graph.Reachable 0 6 := r2.trans h6.reachable
  have h7 : graph.Adj 8 7 := by decide +kernel
  have r7 : graph.Reachable 0 7 := r8.trans h7.reachable
  have h13 : graph.Adj 9 13 := by decide +kernel
  have r13 : graph.Reachable 0 13 := r9.trans h13.reachable
  have h12 : graph.Adj 11 12 := by decide +kernel
  have r12 : graph.Reachable 0 12 := r11.trans h12.reachable
  have h4 : graph.Adj 3 4 := by decide +kernel
  have r4 : graph.Reachable 0 4 := r3.trans h4.reachable
  have h17 : graph.Adj 18 17 := by decide +kernel
  have r17 : graph.Reachable 0 17 := r18.trans h17.reachable
  have h5 : graph.Adj 6 5 := by decide +kernel
  have r5 : graph.Reachable 0 5 := r6.trans h5.reachable
  have h14 : graph.Adj 7 14 := by decide +kernel
  have r14 : graph.Reachable 0 14 := r7.trans h14.reachable
  have h16 : graph.Adj 12 16 := by decide +kernel
  have r16 : graph.Reachable 0 16 := r12.trans h16.reachable
  have h15 : graph.Adj 5 15 := by decide +kernel
  have r15 : graph.Reachable 0 15 := r5.trans h15.reachable
  fin_cases v
  · exact r0
  · exact r1
  · exact r2
  · exact r3
  · exact r4
  · exact r5
  · exact r6
  · exact r7
  · exact r8
  · exact r9
  · exact r10
  · exact r11
  · exact r12
  · exact r13
  · exact r14
  · exact r15
  · exact r16
  · exact r17
  · exact r18
  · exact r19

theorem source_connected : graph.Connected where
  nonempty := inferInstance
  preconnected v w := (source_reachable v).symm.trans (source_reachable w)

end
end Mettapedia.GraphTheory.FourColor.TwoCellCycleObstruction
