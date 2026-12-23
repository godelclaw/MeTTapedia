import Mettapedia.Combinatorics.WitnessRigidity.MomentLiftRequired

/-!
# Least simultaneous costs for attaining the worst ambiguity
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MomentLift
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
open InspectionLift MomentPrice CompletionMoment
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {f : X → ℕ} {g : Y → ℕ}
variable {s : Finset ℕ} {m k n r : ℕ} {u : ℕ → ℝ} {d : ℝ}
theorem minimal (hk : k < m)
    (hu : remainder (levels m k) Nat.cast u ≠ 0)
    (h : Attains m k (levels m k) u n r (2 * |remainder (levels m k) Nat.cast u|)) :
    m.choose k ≤ n ∧ (m-1).choose k ≤ r := by
  obtain ⟨I,X,Y,_,_,_,_,A,p,q,f,g,t,V,hp,hq,hd,ht,hc,hf,hg,hi,hr,he⟩ := h
  have hn : contrast p q (weak V ∘ f) (weak V ∘ g) u ≠ 0 := by
    apply abs_pos.mp
    exact (mul_pos (by norm_num) (abs_pos.mpr hu)).trans_eq he.symm
  have hh := (peak (nat_inj _) (spec hk) hp hq (within hp hq hf hg)
    (moments hp hq hd ht hc) hn he).2 m member
  rw [← hi]
  rcases hh with h|h
  · exact requires hp hq hd ht hc hr hg hk h.1 h.2
  have hd' : Deletions q p g f := fun i => (hd i).symm
  have hc' : ¬ Exposes q p g f t (unit V) k := by
    rintro ⟨z,hz,hz'⟩
    exact hc ⟨z,hz.symm,hz'⟩
  exact requires hq hp hd' ht hc' hr hf hk h.1 h.2

def ambiguity (m k : ℕ) := 2 * |remainder (levels m k) Nat.cast yes|

theorem positive_ambiguity (hk : k < m) : 0 < ambiguity m k :=
  mul_pos (by norm_num) (abs_pos.mpr (acceptance_ne (spec hk) origin))

theorem sharp (hk : k < m) :
    Attains m k (levels m k) yes (m.choose k) ((m-1).choose k) (ambiguity m k) ∧
    ∀ n r d, Attains m k (levels m k) yes n r d →
      d ≤ ambiguity m k ∧ (d = ambiguity m k → m.choose k ≤ n ∧ (m-1).choose k ≤ r) := by
  refine ⟨realize (Subset.refl _) (spec hk) hk (fun _ => ceiling hk) yes,?_⟩
  intro n r d h
  exact ⟨upper h (fit (nat_inj _) (spec hk) yes) (abs_nonneg _),
    fun he => minimal hk (acceptance_ne (spec hk) origin) (by subst d; exact h)⟩

end Mettapedia.Combinatorics.WitnessRigidity.MomentLift
