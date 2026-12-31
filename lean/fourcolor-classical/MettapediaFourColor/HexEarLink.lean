import MettapediaFourColor.TwinEarStep

/-!
# A closed circuit of neighbours exhausts the link
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
open SimpleGraphDartRotation
variable {W : Type} {H : SimpleGraph W} {A B L R : Set W} {z z' : Fin 6 → W} {x y : W} {ρ : Data H}

variable [Finite W] [H.LocallyFinite] (geo : WheelGeometricDomain.Data ρ)
include geo

/-- Each spoke already has both incident triangles, so following the
rotation can never reach a vertex outside the circuit. -/
theorem full_link {k : ℕ} [NeZero k] (v : Fin k → W) (spoke : ∀ i, H.Adj x (v i))
    (loop : ∀ i, H.Adj (v i) (v (i + 1))) (apart : ∀ i, v (i - 1) ≠ v (i + 1))
    (edge : H.Adj x y) : ∃ i, v i = y := by
  refine RingCut.spin geo.cyclic (fun a => ∃ i, v i = a) (spoke 0) edge ⟨0,rfl⟩ ?_
  rintro _ a c ⟨i,rfl⟩
  have n : H.Adj (v i) (v (i - 1)) := by simpa using (loop (i - 1)).symm
  by_cases e : a = v (i - 1)
  · exact ⟨_,e.symm⟩
  have t := Rolling.unique_other geo (spoke i) (spoke _) n (spoke _) (loop i)
    (apart i) c.2.1 (RingCut.across c geo.triangular) (Ne.symm e)
  exact ⟨_,t⟩

variable (s : Fence H A B z)
include s

theorem point_link (adj : ∀ i, H.Adj (z i) x) (h : y ∈ A) (a : H.Adj x y) : False := by
  obtain ⟨j,rfl⟩ := full_link geo z (fun i => (adj i).symm) s.rim
    (fun i => s.dist.ne ((show ∀ i : Fin 6, i - 1 ≠ i + 1 by decide +kernel) i)) a
  exact (s.outside j).1 h

omit s in
theorem arc_link {a b c d t : W} (l : t ∈ A)
    (sp : H.Adj a x ∧ H.Adj b x ∧ H.Adj c x ∧ H.Adj d x) (xt : H.Adj x t)
    (ab : H.Adj a b) (bc : H.Adj b c) (cd : H.Adj c d) (dt : H.Adj d t) (ta : H.Adj t a)
    (ac : a ≠ c) (bd : b ≠ d) (ad : a ≠ d)
    (oa : a ∉ A) (ob : b ∉ A) (oc : c ∉ A) (od : d ∉ A)
    (h : y ∈ A) (e : H.Adj x y) : y = t := by
  let v : Fin 5 → W := ![a,b,c,d,t]
  have spoke : ∀ i, H.Adj x (v i) := by
    intro i
    fin_cases i
    · exact sp.1.symm
    · exact sp.2.1.symm
    · exact sp.2.2.1.symm
    · exact sp.2.2.2.symm
    · exact xt
  have loop : ∀ i, H.Adj (v i) (v (i + 1)) := by
    intro i
    fin_cases i
    · exact ab
    · exact bc
    · exact cd
    · exact dt
    · exact ta
  have sep : ∀ i, v (i - 1) ≠ v (i + 1) := by
    intro i
    fin_cases i
    · exact (show t ≠ b from fun h => ob (h ▸ l))
    · exact ac
    · exact bd
    · exact (show c ≠ t from fun h => oc (h.symm ▸ l))
    · exact ad.symm
  obtain ⟨i,f⟩ := full_link geo v spoke loop sep e
  have hv : v i ∈ A := f.symm ▸ h
  fin_cases i
  · exact (oa hv).elim
  · exact (ob hv).elim
  · exact (oc hv).elim
  · exact (od hv).elim
  exact f.symm

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
