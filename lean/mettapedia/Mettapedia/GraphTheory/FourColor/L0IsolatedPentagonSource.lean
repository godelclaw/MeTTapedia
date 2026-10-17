import Mettapedia.GraphTheory.FourColor.DualTruncateResidualCertificate3
import Mettapedia.GraphTheory.FourColor.CubicRotationGeometryLabels
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationDartColoring
import Mettapedia.GraphTheory.FourColor.L0CanonicalSourceField

/-! # An isolated-pentagon source outside adjacent-pentagon recognition

The saved IPR-C78 rotation has a native L₀ site, checked separately by the
source replay. Here the kernel checks all of its actual facial cycles and
an explicit proper source field. No root has two incident pentagonal faces,
regardless of the colouring or recolouring history.

This rejects unconditional adjacent-pentagon source supply. It does not
reject supply under hypothetical permanent blocking or the L₀ contract;
the saved exterior field has a literal one-component rim repair.
-/

namespace Mettapedia.GraphTheory.FourColor.L0IsolatedPentagonSource

open CubicRotationByteCertificate CubicRotationGeometryLabels
open GoertzelV24FaceOrbitIncidence GoertzelV24OrbitFaceCurvatureBulk
open GoertzelV24OrbitFaceTwoSided GoertzelV24FaceDualConnectedness

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev code := DualTruncateResidualCertificates.Residual3.source
abbrev valid := DualTruncateResidualCertificates.Residual3.source_valid
abbrev original := code.rotation valid

def labelsWord : ByteArray := ByteArray.mk #[
  1, 2, 0, 1, 0, 3, 3, 0, 4, 3, 4, 5, 5, 4, 6, 5, 6, 7, 7, 6, 8, 7, 8, 9, 9, 8, 10, 9, 10, 11, 11, 10,
  12, 11, 12, 13, 13, 12, 14, 13, 14, 15, 15, 14, 16, 15, 16, 17, 17, 16, 2, 17, 2, 1, 0, 2, 18, 18, 2, 19, 19, 2, 16, 19,
  16, 20, 20, 16, 14, 20, 14, 21, 21, 14, 12, 21, 12, 22, 22, 12, 10, 22, 10, 23, 23, 10, 8, 23, 8, 24, 24, 8, 6, 24, 6, 25,
  25, 6, 4, 25, 4, 26, 26, 4, 0, 26, 0, 18, 26, 18, 27, 27, 18, 19, 27, 19, 28, 28, 19, 20, 28, 20, 29, 29, 20, 21, 29, 21,
  22, 29, 22, 30, 30, 22, 23, 30, 23, 31, 31, 23, 24, 31, 24, 25, 31, 25, 32, 32, 25, 26, 32, 26, 27, 32, 27, 33, 33, 27, 28, 33,
  28, 29, 33, 29, 30, 33, 30, 31, 33, 31, 32, 1, 3, 34, 34, 3, 5, 34, 5, 35, 35, 5, 7, 35, 7, 36, 36, 7, 9, 36, 9, 11,
  36, 11, 37, 37, 11, 13, 37, 13, 38, 38, 13, 15, 38, 15, 17, 38, 17, 39, 39, 17, 1, 39, 1, 34, 39, 34, 40, 40, 34, 35, 40, 35,
  36, 40, 36, 37, 40, 37, 38, 40, 38, 39
]

def representativesWord : ByteArray := ByteArray.mk #[
  2, 0, 1, 5, 8, 11, 14, 17, 20, 23, 26, 29, 32, 35, 38, 41, 44, 47, 56, 59, 65, 71, 77, 83, 89, 95, 101, 110, 116, 122, 131, 137,
  146, 155, 173, 179, 185, 194, 200, 209, 218
]

def offsetsWord : ByteArray := ByteArray.mk #[
  0, 0, 0, 1, 5, 0, 1, 4, 0, 2, 5, 0, 1, 4, 0, 2, 5, 0, 1, 4, 0, 2, 5, 0, 1, 4, 0, 2, 5, 0, 1, 4,
  0, 2, 5, 0, 1, 4, 0, 2, 5, 0, 1, 4, 0, 2, 5, 0, 1, 4, 2, 2, 1, 5, 1, 5, 0, 1, 4, 0, 1, 3, 3, 2,
  2, 0, 1, 1, 3, 2, 2, 0, 1, 1, 3, 2, 2, 0, 1, 1, 3, 2, 2, 0, 1, 1, 3, 2, 2, 0, 1, 1, 3, 2, 2, 0,
  1, 1, 3, 2, 2, 0, 1, 1, 3, 2, 2, 4, 3, 3, 0, 1, 2, 5, 2, 4, 0, 1, 3, 5, 2, 4, 0, 1, 3, 4, 2, 3,
  5, 3, 4, 0, 1, 3, 5, 2, 4, 0, 1, 3, 4, 2, 3, 5, 3, 4, 0, 1, 3, 5, 2, 4, 5, 3, 4, 0, 1, 3, 4, 2,
  3, 5, 3, 4, 4, 4, 3, 5, 5, 4, 4, 2, 4, 0, 1, 3, 5, 2, 4, 0, 1, 3, 5, 2, 4, 0, 1, 3, 4, 2, 3, 5,
  3, 4, 0, 1, 3, 5, 2, 4, 0, 1, 3, 4, 2, 3, 5, 3, 4, 0, 1, 3, 4, 2, 3, 5, 3, 4, 0, 1, 3, 4, 2, 3,
  5, 3, 4, 4, 4, 3, 5, 5, 4, 4
]

def sizesWord : ByteArray := ByteArray.mk #[
  6, 6, 6, 5, 6, 6, 6, 6, 6, 5, 6, 6, 6, 6, 6, 5, 6, 6, 5, 6, 6, 5, 6, 6, 5, 6, 6, 6, 5, 6, 5, 6,
  5, 6, 6, 5, 6, 5, 6, 5, 6
]

def label (d : original.D) : Fin 41 :=
  Fin.ofNat 41 (labelsWord.get! (index d)).toNat

def representative (f : Fin 41) : original.D :=
  position 78 (representativesWord.get! f.val).toNat

def faceSize (f : Fin 41) : Nat := (sizesWord.get! f.val).toNat

def offset (d : original.D) : Nat := (offsetsWord.get! (index d)).toNat

private theorem labels_invariant : ∀ d, label (original.phi d) = label d := by
  decide +kernel

private theorem labels_represented : ∀ f, label (representative f) = f := by
  decide +kernel

private theorem representative_reached : ∀ d,
    (original.phi ^ offset d) d = representative (label d) := by
  decide +kernel

private theorem labels_separated : ∀ d, label d ≠ label (original.alpha d) := by
  decide +kernel

/-- Every label is an actual facial orbit of the supplied rotation. -/
def reading : FaceReading original 41 where
  label := label
  representative := representative
  invariant := labels_invariant
  represented := labels_represented
  inOrbit d := ⟨(offset d : Int), by simpa using representative_reached d⟩
  separated := labels_separated

private theorem sizes_checked : ∀ f : Fin 41,
    (Finset.univ.filter fun d : original.D => label d = f).card = faceSize f ∧
    (faceSize f = 5 ∨ faceSize f = 6) := by
  decide +kernel

theorem face_sizes (d : original.D) :
    (original.faceOrbit d).card = faceSize (label d) := by
  have same : original.faceOrbit d = Finset.univ.filter (fun e : original.D => label e = label d) := by
    ext e
    rw [original.mem_faceOrbit]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · exact fun h => (reading.label_sameCycle h).symm
    · intro h
      have de := reading.inOrbit d
      have ee := reading.inOrbit e
      change original.phi.SameCycle d (representative (label d)) at de
      change original.phi.SameCycle e (representative (label e)) at ee
      rw [h] at ee
      exact de.trans ee.symm
  rw [same]
  exact (sizes_checked _).1

theorem two_sided : OrbitFacesTwoSided original := reading.twoSided

theorem spherical : OrbitSphericalCubicMapData original where
  cubic := code.cubic valid
  euler := by rw [reading.face_count]; decide +kernel

theorem fullerene : OrbitFaceFullerene original :=
  reading.fullerene (fun f => by
    change (Finset.univ.filter fun d : original.D => label d = f).card = 5 ∨
      (Finset.univ.filter fun d : original.D => label d = f).card = 6
    have h := sizes_checked f
    rw [h.1]
    exact h.2)

private theorem isolated_labels : ∀ d,
    ¬(faceSize (label d) = 5 ∧ faceSize (label (original.alpha d)) = 5) := by
  decide +kernel

/-- No edge joins two pentagonal faces, for the literal supplied map. -/
theorem no_adjacent_pentagons (d : original.D) :
    ¬((original.faceOrbit d).card = 5 ∧
      (original.faceOrbit (original.alpha d)).card = 5) := by
  rw [face_sizes,face_sizes]
  exact isolated_labels d

/-- This excludes every source root of the marked-pair repair theorem.
The assertion depends only on geometry, so changing colours cannot supply
such a root. -/
theorem no_marked_pair_root (d : original.D) :
    ¬((original.faceOrbit (original.rho d)).card = 5 ∧
      (original.faceOrbit d).card = 5) := by
  have same : original.faceOrbit (original.rho d) =
      original.faceOrbit (original.alpha d) := by
    have turn : original.phi (original.alpha d) = original.rho d := by
      simp only [RotationSystem.phi,Equiv.Perm.mul_apply,original.alpha_involutive]
    rw [← turn]
    exact (original.faceOrbit_eq_of_sameCycle
      (Equiv.Perm.SameCycle.apply_right (Equiv.Perm.SameCycle.refl original.phi (original.alpha d)))).symm
  rw [same]
  exact fun h => no_adjacent_pentagons d ⟨h.2,h.1⟩

def sourceFieldWord : ByteArray := ByteArray.mk #[
  2, 1, 3, 1, 3, 2, 3, 3, 1, 1, 2, 2, 3, 1, 3, 2, 3, 1, 3, 2, 3, 1, 3, 2, 3, 1, 3, 2, 3, 1, 3, 2,
  3, 3, 1, 2, 1, 2, 2, 3, 3, 1, 2, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 2, 1, 3, 3, 2, 1, 1, 3, 1,
  2, 2, 3, 1, 1, 2, 3, 1, 2, 1, 3, 2, 1, 3, 2, 1, 2, 3, 3, 1, 3, 2, 2, 1, 2, 1, 2, 1, 3, 1, 2, 2,
  1, 3, 2, 1, 2, 3, 1, 2, 3, 1, 2, 1, 3, 3, 2, 3, 1, 1, 2, 1, 2
]

def sourceValue (e : Fin 117) : Color := wordColour sourceFieldWord e.val

private theorem source_stars : ∀ (v : Fin 78),
    Function.Injective (fun i : Fin 3 => sourceValue (code.edge (v,i))) := by
  unfold Function.Injective
  decide +kernel

/-- A concrete proper field establishes nonvacuous source colourability;
no complete Four Colour theorem or target colour table is used. -/
def sourceField : original.EdgeColoring Color :=
  SimpleGraph.Coloring.mk sourceValue (by
    intro e f adjacent
    obtain ⟨different,v,he,hf⟩ := adjacent
    obtain ⟨d,hd,hv⟩ := original.mem_endpoints_iff.mp he
    obtain ⟨q,hq,hw⟩ := original.mem_endpoints_iff.mp hf
    have de : code.edge d = e := original.mem_dartsOn.mp hd
    have qe : code.edge q = f := original.mem_dartsOn.mp hq
    change d.1 = v at hv
    change q.1 = v at hw
    have ds : d = (v,d.2) := Prod.ext hv rfl
    have qs : q = (v,q.2) := Prod.ext hw rfl
    intro same
    have values : sourceValue (code.edge d) = sourceValue (code.edge q) :=
      (congrArg sourceValue de).trans (same.trans (congrArg sourceValue qe).symm)
    rw [ds,qs] at values
    have slots : d.2 = q.2 := source_stars v values
    exact different (de.symm.trans ((congrArg code.edge (Prod.ext (hv.trans hw.symm) slots)).trans qe)))

theorem source_tait : original.IsTaitEdgeColoring sourceField :=
  fun e => wordColour_nonzero sourceFieldWord e.val

/-- The six literal old-path boundary darts in their retained cyclic order. -/
def port : Fin 6 → original.D := ![(3,0),(32,2),(31,2),(31,0),(4,2),(3,2)]

def observedWord : FullereneL0ColourContract.Word :=
  fun p => sourceField (original.edgeOf (port p))

theorem canonical_word : observedWord = L0CanonicalObstruction.exteriorWord false := by
  funext p
  change sourceValue (code.edge (port p)) = L0CanonicalObstruction.exteriorWord false p
  revert p
  decide +kernel

/-- The obstruction is present even at the canonical proper smaller-path
profile, before that field reaches the finishing domain. -/
theorem canonical_field_without_marked_source :
    original.IsTaitEdgeColoring sourceField ∧
    FullereneL0ColourContract.OldExtension observedWord ![purple,blue,red] ∧
    ¬ L0RimCoclosure.Ready observedWord ∧
    ∀ d : original.D,
      ¬((original.faceOrbit (original.rho d)).card = 5 ∧
        (original.faceOrbit d).card = 5) := by
  refine ⟨source_tait,?_,?_,no_marked_pair_root⟩
  · rw [canonical_word]
    exact L0CanonicalSourceField.first_profile_extends_path
  · rw [canonical_word]
    exact L0CanonicalSourceField.first_profile_not_ready

end
end Mettapedia.GraphTheory.FourColor.L0IsolatedPentagonSource
