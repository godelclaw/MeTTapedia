import Mettapedia.GraphTheory.FourColor.CubicRotationByteCertificate
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationBridgeFace
import Mettapedia.GraphTheory.FourColor.GoertzelV24OrbitFaceCurvatureBulk
import Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality

/-! # Geometry from literal facial readings and parent edges

An invariant face label and an actual representative in the same facial
orbit classify the quotient faces. Distinct labels on opposite darts
exclude bridges. A decreasing rank on actual parent edges proves primal
connectedness. These arguments are uniform in the number of vertices,
edges and faces; no colouring is used.
-/

namespace Mettapedia.GraphTheory.FourColor.CubicRotationGeometryLabels

open CubicRotationByteCertificate GoertzelV24FaceDualConnectedness
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceOrbitPartitionBridge
open GoertzelV24OrbitFaceTwoSided GoertzelV24TwoEdgeCutMinimality
open GoertzelV24RotationEdgeBridge GoertzelV24RotationBridgeFace
open GoertzelV24OrbitFaceCurvatureBulk

noncomputable section
universe u v
variable {V : Type u} {E : Type v}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Primitive observations of the actual facial permutation, rather than
an assumed face count or an assumed spherical embedding. -/
structure FaceReading (RS : RotationSystem V E) (f : Nat) where
  label : RS.D → Fin f
  representative : Fin f → RS.D
  invariant : ∀ d, label (RS.phi d) = label d
  represented : ∀ a, label (representative a) = a
  inOrbit : ∀ d, RS.phi.SameCycle d (representative (label d))
  separated : ∀ d, label d ≠ label (RS.alpha d)

namespace FaceReading
variable {RS : RotationSystem V E} {f : Nat} (reading : FaceReading RS f)
include reading

theorem label_pow (n : Nat) (d : RS.D) :
    reading.label ((RS.phi ^ n) d) = reading.label d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, reading.invariant]
    exact ih

theorem label_sameCycle {d e : RS.D} (h : RS.phi.SameCycle d e) :
    reading.label d = reading.label e := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have hp := reading.label_pow n d
  rw [hn] at hp
  exact hp.symm

def quotientLabel : OrbitFace RS → Fin f :=
  Quotient.lift reading.label (fun _ _ h => reading.label_sameCycle h)

/-- All facial orbits, including those away from the removed ring, are retained. -/
def faces : OrbitFace RS ≃ Fin f :=
  Equiv.ofBijective reading.quotientLabel ⟨by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro d e h
    change reading.label d = reading.label e at h
    apply Quotient.sound
    exact (reading.inOrbit d).trans
      (by rw [h]; exact (reading.inOrbit e).symm), by
    intro a
    exact ⟨dartOrbitFace RS (reading.representative a), reading.represented a⟩⟩

theorem face_count : Fintype.card (OrbitFace RS) = f := by
  simpa using Fintype.card_congr reading.faces

theorem twoSided : OrbitFacesTwoSided RS := by
  intro d h
  exact reading.separated d (reading.label_sameCycle (Quotient.exact h))

theorem bridgeFree : EdgeBridgeFree RS := by
  intro d
  by_contra h
  exact reading.separated d
    (reading.label_sameCycle (phi_sameCycle_alpha_of_not_edgeDeleted_reachable RS d h))

theorem face_sizes
    (sizes : ∀ a : Fin f,
      (Finset.univ.filter (fun d : RS.D => reading.label d = a)).card = 5 ∨
      (Finset.univ.filter (fun d : RS.D => reading.label d = a)).card = 6)
    (a : OrbitFace RS) :
    (orbitFaceDarts RS a).card = 5 ∨ (orbitFaceDarts RS a).card = 6 := by
  have h : orbitFaceDarts RS a =
      Finset.univ.filter (fun d : RS.D => reading.label d = reading.faces a) := by
    ext d
    simp only [GoertzelV24FaceOrbitIncidence.orbitFaceDarts,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact reading.faces.injective.eq_iff.symm
  rw [h]
  exact sizes (reading.faces a)

theorem fullerene
    (sizes : ∀ a : Fin f,
      (Finset.univ.filter (fun d : RS.D => reading.label d = a)).card = 5 ∨
      (Finset.univ.filter (fun d : RS.D => reading.label d = a)).card = 6) :
    OrbitFaceFullerene RS := by
  intro a
  rw [orbitFaceBoundarySimple_of_twoSided RS reading.twoSided a]
  exact reading.face_sizes sizes a

end FaceReading

/-- A parent is an actual edge incidence. A decreasing rank gives a terminating
path to the same root for every vertex, without a supplied connectivity claim. -/
theorem connected_of_rank (RS : RotationSystem V E) (root : V)
    (parentDart : V → RS.D) (atVertex : ∀ v, RS.vertOf (parentDart v) = v)
    (rank : V → Nat)
    (decrease : ∀ v, v ≠ root →
      rank (RS.vertOf (RS.alpha (parentDart v))) < rank v) :
    (rotationPrimalGraph RS).Connected := by
  let _ : Nonempty V := ⟨root⟩
  let parent := fun v => RS.vertOf (RS.alpha (parentDart v))
  have adjacent (v : V) : (rotationPrimalGraph RS).Adj v (parent v) :=
    ⟨parentDart v, atVertex v, rfl⟩
  have reach : ∀ n : Nat, ∀ v, rank v = n →
      (rotationPrimalGraph RS).Reachable root v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv
      by_cases hz : v = root
      · subst v
        exact .rfl
      · exact (ih (rank (parent v)) (hv ▸ decrease v hz) (parent v) rfl).trans
          (adjacent v).reachable.symm
  exact ⟨fun v w => (reach (rank v) v rfl).symm.trans (reach (rank w) w rfl)⟩

/-- The decoded three slots already carry one cyclic order. -/
theorem code_rotationCyclic {n m : Nat} [NeZero n] [NeZero m]
    (code : Code n m) (valid : code.Valid) :
    VertexRotationCyclic (code.rotation valid) := by
  rintro ⟨v, i⟩ ⟨w, j⟩ h
  change v = w at h
  subst w
  have step : ∃ k : Fin 3,
      ((code.rotation valid).rho ^ k.val) (v, i) = (v, j) := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact ⟨0, by rfl⟩
      | exact ⟨1, by rfl⟩
      | exact ⟨2, by simp [pow_succ, Equiv.Perm.mul_apply, Code.rotation, Code.rho] <;> rfl⟩
  obtain ⟨k, hk⟩ := step
  exact ⟨(k.val : Int), by simpa only [zpow_natCast] using hk⟩

end
end Mettapedia.GraphTheory.FourColor.CubicRotationGeometryLabels
