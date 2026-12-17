import Mettapedia.Combinatorics.WitnessRigidity.ObservationBits

/-!
# The leading part of a univariate section is independent of context

For local observations on a product of state spaces, changing
the other components of a section of degree at most d + 1
changes that section by a function of degree at most d.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Observation

variable {J K : Type*} [DecidableEq J] [Field K]
  {X : J → Type*} {V : ∀ j, Set (X j → K)} {P : ∀ j, X j → Prop}
  {f g : (∀ j, X j) → K} {d : ℕ} {a b : ∀ j, X j} {j : J}

open Function

def restrictAt (f : (∀ j, X j) → K) (j : J) (a : ∀ i, X i) :=
  fun x : X j => f (update a j x)

theorem local_section (h : f ∈ localReads V) (j : J) (a : ∀ i, X i) :
    restrictAt f j a ∈ power (V j) 1 := by
  obtain ⟨i,u,l,rfl⟩ := h
  by_cases e : i = j
  · subst i
    unfold restrictAt
    simpa using observe l
  unfold restrictAt
  simpa [e] using constant (X := X j) (V := V j) (d := 1) (u (a i))

theorem section_power (h : f ∈ power (localReads V) d) (j : J) (a : ∀ i, X i) :
    restrictAt f j a ∈ power (V j) d := by
  have r := pullback (W := V j) (fun x => update a j x)
    (fun _ q => local_section q j a) h
  rwa [Nat.mul_one] at r

theorem section_law (V : ∀ j, Set (X j → K)) (j : J) (a b : ∀ i, X i) (d : ℕ) :
    LinearLaw (fun f => (restrictAt f j a - restrictAt f j b) ∈ power (V j) d) := by
  constructor
  · rw [show restrictAt (fun _ : ∀ i, X i => (0:K)) j a = restrictAt (fun _ => 0) j b by rfl,sub_self]
    exact (power (V j) d).zero_mem
  · intro f g h v
    convert (power (V j) d).add_mem h v using 1
    ext x
    simp only [Pi.sub_apply,Pi.add_apply,restrictAt]
    ring
  intro c f h
  convert (power (V j) d).smul_mem c h using 1
  ext x
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,restrictAt,mul_sub]

theorem section_difference (h : f ∈ power (localReads V) (d+1)) (j : J) (a b : ∀ i, X i) :
    restrictAt f j a - restrictAt f j b ∈ power (V j) d := by
  apply power_induction (section_law V j a b d) _ h
  intro n hn u hu
  by_cases equal : ∀ i, restrictAt (u i) j a = restrictAt (u i) j b
  · have eq : restrictAt (fun x => ∏ i, u i x) j a = restrictAt (fun x => ∏ i, u i x) j b :=
      funext fun x => prod_congr rfl fun i _ => congrFun (equal i) x
    rw [eq,sub_self]
    simp
  push Not at equal
  obtain ⟨i,ne⟩ := equal
  obtain ⟨k,v,e,w⟩ := hu i
  have nk : k ≠ j := by
    rintro rfl
    exact ne (by funext x; simp [w,restrictAt])
  have low (z : ∀ i, X i) : restrictAt (fun x => ∏ i, u i x) j z ∈ power (V j) d := by
    have r := product (univ.erase i) (fun l => restrictAt (u l) j z)
      (fun _ => 1) (fun l _ => local_section (hu l) j z)
    have h := (power (V j) d).smul_mem (v (z k))
      (power_mono (by simp; omega) r)
    convert h using 1
    ext x
    rw [Pi.smul_apply,smul_eq_mul,restrictAt,← mul_prod_erase _ _ (mem_univ i),w]
    simp [restrictAt,nk]
  exact (power (V j) d).sub_mem (low a) (low b)

end Observation

end Mettapedia.Combinatorics.WitnessRigidity
