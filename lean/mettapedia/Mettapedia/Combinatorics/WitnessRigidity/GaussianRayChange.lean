import Mettapedia.Combinatorics.WitnessRigidity.GaussianRayTwin
import Mettapedia.Combinatorics.WitnessRigidity.GaussianTermRotation

/-!
# Changing the reference direction while preserving equality in the counting bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianRay
open AddMonoidAlgebra Complex PhaseChoice GaussianTerm GaussianStar Finset
open scoped Classical

variable {F : Frame} {y z : Row} {i j k : Idx} {S : Finset Row}

noncomputable def adjust (a : Term) (b : Idx → Term) (y : Row) : Row :=
  fun i => y i*a*(b i)⁻¹

theorem adjust_injective (a : Term) (b : Idx → Term) : Function.Injective (adjust a b) := by
  intro y z e
  funext i
  exact mul_right_cancel (mul_right_cancel (congrFun e i : y i*a*(b i)⁻¹ = z i*a*(b i)⁻¹))

structure Change (F G : Frame) (r : P) (a : Term) (b : Idx → Term) : Prop where
  nz : r ≠ 0
  center : G.C = F.C*a.pol*r
  side : ∀ i, G.A i = F.A i*(b i).pol*r

variable {G : Frame} {r : P} {a : Term} {b : Idx → Term}

theorem Change.solves (h : Change F G r a b) (p : F.Solves y) :
    G.Solves (adjust a b y) := by
  have t (i) : G.A i * (adjust a b y i).pol = F.A i * (y i).pol * (a.pol*r) := by
    rw [h.side,adjust,Term.pol_mul,Term.pol_mul]
    linear_combination F.A i * (y i).pol * a.pol * r * (b i).inverse
  unfold Frame.Solves
  simp only [t,← sum_mul,h.center,mul_assoc F.C,← add_mul]
  rw [show F.C + ∑ i, F.A i * (y i).pol = 0 from p,zero_mul]

theorem Change.full (h : Change F G r a b) (f : Full F S) :
    Full G (S.image (adjust a b)) := by
  refine ⟨?_,?_,by rw [card_image_of_injective _ (adjust_injective _ _)]; exact f.large⟩
  · intro y p
    obtain ⟨z,m,rfl⟩ := mem_image.mp p
    exact h.solves (f.ok z m)
  intro i e
  rw [h.center,h.side] at e
  have eq : F.A i = F.C*(a*(b i)⁻¹).pol := by
    apply mul_right_cancel₀ (b i).pol_ne
    rw [Term.pol_mul,mul_assoc, mul_assoc (Term.pol a), ← Term.pol_mul (b i)⁻¹,
      inv_mul_cancel,Term.pol_one,mul_one]
    exact mul_right_cancel₀ h.nz e
  exact f.diff i ((F.side i).ratio F.center eq).2

theorem rotate (F : Frame) (w : ℂ) (n : w ≠ 0) (a : Term) (b : Idx → Term)
    (u : a.deg = 0) (v : ∀ i, (b i).deg = 0)
    (c : First (F.C.coeff 0 * a.phase * w))
    (s : ∀ i, First (base F i * (b i).phase * w)) :
    ∃ G, Change F G (scale w) a b := by
  let G : Frame := ⟨F.C*a.pol*scale w,fun i => F.A i*(b i).pol*scale w,F.D,F.d,
    F.center.rotate n u c,fun i => (F.side i).rotate n (v i) (s i),F.high⟩
  exact ⟨G,scale_ne n,rfl,fun _ => rfl⟩

end Mettapedia.Combinatorics.WitnessRigidity.GaussianRay
