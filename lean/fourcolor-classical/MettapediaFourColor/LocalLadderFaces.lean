import MettapediaFourColor.LocalLadderSeed
import MettapediaFourColor.LocalLadderDistinct

/-! # Counting face orbits using the named representatives -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
variable {k : ℕ}

open SimpleGraphDartRotation GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceTwoSided GoertzelV24OrderedCutFaceReturnProfile

theorem coherent (d e : D k)
    (h : dartOrbitFace (data k).toRotationSystem (number k d) =
      dartOrbitFace (data k).toRotationSystem (number k e)) :
    label d = label e := by
  let ρ := (data k).toRotationSystem.phi
  let L (w : (graph k).Dart) := label ((number k).symm w)
  have s (w : (graph k).Dart) : L (ρ w) = L w := by
    obtain ⟨a,rfl⟩ := (number k).surjective w
    simp only [L,ρ,face_step,Equiv.symm_apply_apply,invariant]
  have t : ρ.SameCycle (number k d) (number k e) := Quotient.exact h
  obtain ⟨m,_,b⟩ := t.exists_pow_eq'
  have all (r : ℕ) : L ((ρ ^ r) (number k d)) = L (number k d) := by
    induction r with
    | zero => rfl
    | succ r ih => rw [pow_succ',Equiv.Perm.mul_apply,s,ih]
  have z := all m
  rw [b] at z
  simpa only [L,Equiv.symm_apply_apply] using z.symm


theorem two_sided (k : ℕ) : OrbitFacesTwoSided (data k).toRotationSystem := by
  intro x
  obtain ⟨d,rfl⟩ := (number k).surjective x
  change _ ≠ dartOrbitFace (data k).toRotationSystem (number k d).symm
  rw [reversal]
  intro e
  have a := coherent _ _ e
  have b := invariant d
  exact different (port d.1 d.2) (back d.1 d.2) (a.symm.trans b.symm)


theorem face_bound (k : ℕ) : Fintype.card (Codes k) ≤
    Fintype.card (OrbitFace (data k).toRotationSystem) := by
  choose d u using seed k
  apply Fintype.card_le_of_injective
    (fun c : Codes k => dartOrbitFace (data k).toRotationSystem (number k (d c)))
  intro s t e
  exact name_inj k ((u s).symm.trans ((coherent _ _ e).trans (u t)))

theorem count_codes (k : ℕ) : 2 * Fintype.card (Codes k) = Fintype.card (V k) + 4 := by
  have a : h k - 1 + 1 = h k := by unfold h; omega
  have b := wide k
  simp only [Codes,V,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Row,I,J,X,Y]
  have z : (h k - 1) * m k + m k = h k * m k := by
    simpa only [add_mul,one_mul] using congrArg (· * m k) a
  rw [add_mul,one_mul,mul_left_comm (h k)]
  omega

end
end FourColor.Augment.Local.Ladder
