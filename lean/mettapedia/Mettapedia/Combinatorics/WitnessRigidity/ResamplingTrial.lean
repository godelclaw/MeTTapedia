import Mettapedia.Combinatorics.WitnessRigidity.ResamplingCode

/-!
# Resampling a hidden state with unchanged reading

First pick a uniform incidence (x,y) with y in K(x). Given x and the
public reading f(y), draw z uniformly among the possible values of y.
Both (x,y) and (x,z) are uniform incidences.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Resampling
open Finset Real Orbit

variable {A B C : Type*} [DecidableEq C] {S : Finset A} {K : A → Finset B} {f : B → C}

def cell (S : Finset B) (f : B → C) (c : C) := S.filter fun y => f y = c

theorem in_cell {T : Finset B} {y : B} (h : y ∈ T) (f : B → C) :
    y ∈ cell T f (f y) := mem_filter.mpr ⟨h,rfl⟩

theorem cell_pos {T : Finset B} {y : B} (h : y ∈ T) (f : B → C) :
    0 < #(cell T f (f y)) := card_pos.mpr ⟨_,in_cell h f⟩

def same (S : Finset B) (f : B → C) :=
  (S ×ˢ S).filter fun p => f p.1 = f p.2

def trials [DecidableEq A] [DecidableEq B] (S : Finset A) (K : A → Finset B) (f : B → C) : Finset (A × B × B) :=
  S.biUnion fun x => (same (K x) f).image fun t => (x,t)

theorem triple [DecidableEq A] [DecidableEq B] {q : A × B × B} :
    q ∈ trials S K f ↔ q.1 ∈ S ∧ q.2.1 ∈ K q.1 ∧ q.2.2 ∈ K q.1 ∧ f q.2.1 = f q.2.2 := by
  rcases q with ⟨x,y,z⟩
  simp [trials,same,and_assoc]

def instances (S : Finset A) (K : A → Finset B) := ∑ x ∈ S, #(K x)

section
variable [DecidableEq A] [DecidableEq B]

theorem trial_sum (S : Finset A) (K : A → Finset B) (f : B → C)
    (u : A × B × B → ℝ) :
    ∑ p ∈ trials S K f, u p =
      ∑ x ∈ S, ∑ y ∈ K x, ∑ z ∈ cell (K x) f (f y), u (x,y,z) := by
  unfold trials
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro x _
    rw [sum_image (by exact fun a _ b _ e => (Prod.mk.inj e).2)]
    simp only [same,cell,sum_filter,sum_product]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro z _
    by_cases h : f y = f z
    · simp [h]
    · simp [h,Ne.symm h]
  intro a _ b _ e
  apply disjoint_left.mpr
  rintro p ha hb
  obtain ⟨p,_,rfl⟩ := mem_image.mp ha
  obtain ⟨q,_,h⟩ := mem_image.mp hb
  exact e (Prod.mk.inj h.symm).1

def resample (S : Finset A) (K : A → Finset B) (f : B → C)
    (pos : 0 < instances S K) : Law (trials S K f) where
  p t := ((instances S K : ℝ) * #(cell (K t.1) f (f t.2.1)))⁻¹
  pos _ h := by
    have := cell_pos (triple.mp h).2.1 f
    positivity
  total := by
    rw [trial_sum]
    calc
      _ = ∑ x ∈ S, (#(K x) : ℝ) * (instances S K : ℝ)⁻¹ := by
        apply sum_congr rfl
        intro x _
        rw [← nsmul_eq_mul,← sum_const]
        apply sum_congr rfl
        intro y hy
        have := cell_pos hy f
        dsimp only
        rw [sum_const,nsmul_eq_mul]
        field_simp
      _ = 1 := by rw [← sum_mul,← Nat.cast_sum]; exact mul_inv_cancel₀ (by exact_mod_cast pos.ne')

variable (p : 0 < instances S K)

theorem first_mean (f : B → C) (u : A → B → ℝ) :
    (resample S K f p).mean (fun t => u t.1 t.2.1) =
      (instances S K : ℝ)⁻¹ * ∑ x ∈ S, ∑ y ∈ K x, u x y := by
  unfold Law.mean
  simp only [LinearMap.coe_mk,AddHom.coe_mk,trial_sum,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y hy
  have := cell_pos hy f
  simp only [resample,sum_const,nsmul_eq_mul]
  field_simp

theorem swap_mean (f : B → C) (u : A → B → ℝ) :
    (resample S K f p).mean (fun t => u t.1 t.2.2) =
    (resample S K f p).mean (fun t => u t.1 t.2.1) := by
  unfold Law.mean
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  apply sum_nbij' (fun t => (t.1,t.2.2,t.2.1)) (fun t => (t.1,t.2.2,t.2.1))
  · intro t h
    obtain ⟨i,j,k,e⟩ := triple.mp h
    exact triple.mpr ⟨i,k,j,e.symm⟩
  · intro t h
    obtain ⟨i,j,k,e⟩ := triple.mp h
    exact triple.mpr ⟨i,k,j,e.symm⟩
  · intro _ _; rfl
  · intro _ _; rfl
  intro t h
  simp only [resample,(triple.mp h).2.2.2]

end

end Mettapedia.Combinatorics.WitnessRigidity.Resampling
