import Mettapedia.Combinatorics.WitnessRigidity.GaussianRayCompare

/-!
# Changing variables to read the highest coefficients first
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianDual
open AddMonoidAlgebra Complex PhaseChoice GaussianTerm GaussianStar GaussianRay Finset
open scoped Classical

variable {F G : Frame} {y z v : Row} {i j k : Idx} {S : Finset Row}

noncomputable def upside (v y : Row) : Row := fun i => (y i * (v i)⁻¹).flip

theorem upside_deg (v y : Row) (i : Idx) :
    (upside v y i).deg = (v i).deg - (y i).deg := by
  simp [upside,Term.flip]
  omega

theorem upside_phase (v y : Row) (i : Idx) :
    (upside v y i).phase = (y i).phase * (v i).phase⁻¹ := rfl

theorem upside_injective (v : Row) : Function.Injective (upside v) := by
  intro y z h
  funext i
  have e := congrFun h i
  exact Term.ext (by simpa only [upside_deg,sub_right_inj] using congrArg Term.deg e)
    (mul_right_cancel₀ (inv_ne_zero (v i).nz) (congrArg Term.phase e))

theorem upside_hit : Hits (upside v y) k ↔ y k = -v k := by
  constructor
  · intro h
    change upside v y k = -1 at h
    have d := congrArg Term.deg h
    have p := congrArg Term.phase h
    simp only [upside_deg,Term.deg_neg,Term.deg_one] at d
    simp only [upside_phase,Term.phase_neg,Term.phase_one] at p
    refine Term.ext (by rw [Term.deg_neg]; omega) ?_
    rw [Term.phase_neg,← neg_one_mul (v k).phase]
    exact (mul_inv_eq_iff_eq_mul₀ (v k).nz).mp p
  intro h
  exact Term.ext (by simp [upside_deg,h]) (by simp [upside_phase,h,(v k).nz])

structure MatchTop (F : Frame) (v : Row) : Prop where
  deg : ∀ i, F.d i + (v i).deg = F.D
  phase : ∀ i, (F.A i).coeff (F.d i) * (v i).phase = F.C.coeff F.D

theorem top (f : Full F S) (p : y ∈ S) (g : Gap y k) :
    F.d k + (y k).deg = F.D ∧
    F.C.coeff F.D + (F.A k).coeff (F.d k) * (y k).phase = 0 := by
  obtain ⟨i,j,h⟩ := sides k
  exact g.high h (f.ok _ p) (g.strict h (f.ok _ p) (equal f i j))

theorem matching (f : Full F S) : ∃ v, MatchTop F v := by
  choose r p g using f.gap
  refine ⟨fun i => -(r i i),fun i => (top f (p i) (g i)).1,?_⟩
  intro i
  simp only [Term.phase_neg,mul_neg]
  exact (eq_neg_of_add_eq_zero_left (top f (p i) (g i)).2).symm

theorem MatchTop.hit (m : MatchTop F v) (f : Full F S)
    (p : y ∈ S) (g : Gap y k) : Hits (upside v y) k := by
  obtain ⟨d,a⟩ := top f p g
  apply upside_hit.mpr
  refine Term.ext (add_left_cancel (d.trans (m.deg k).symm)) ?_
  apply mul_left_cancel₀ (F.side k).top
  rw [Term.phase_neg,mul_neg,m.phase]
  exact eq_neg_of_add_eq_zero_right a

end Mettapedia.Combinatorics.WitnessRigidity.GaussianDual
