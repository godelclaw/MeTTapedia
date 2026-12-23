import Mettapedia.Combinatorics.WitnessRigidity.MomentLiftFeasible

/-!
# The exact largest disparity for local verifiers without a small cover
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
theorem attain (hp : Law p) (hq : Law q) (hk : k < m)
    (hs : ∀ i ∈ s, i ≤ m) (hf : ∀ x, f x ∈ s) (hg : ∀ y, g y ∈ s)
    (h : Agree k p q f g Nat.cast) (u : ℕ → ℝ) :
    Attains m k s u (m.choose k) ((m-1).choose k) |contrast p q f g u| := by
  have hc : k < Fintype.card (Fin m) := by simpa
  have ha (x) : f x ≤ Fintype.card (Fin m) := by simpa using hs _ (hf x)
  have hb (y) : g y ≤ Fintype.card (Fin m) := by simpa using hs _ (hg y)
  let L := small hc
  refine ⟨Facet (Fin m) k,Row (Fin m) f × Tape L,Row (Fin m) g × Tape L,
    inferInstance,inferInstance,inferInstance,inferInstance,
    fun _ => Fin m → Bool,population hc p f,population hc q g,record hc f,record hc g,
    trace L,valid L,legal hp ha hc,legal hq hb hc,deletions hp hq ha hb hc h,
    InspectionLift.replay L,hidden hc p q f g,?_,?_,?_,?_,congrArg _ (transfer p q ha hb hc u)⟩
  · intro x _
    rw [Function.comp_apply,output]
    exact hf _
  · intro y _
    rw [Function.comp_apply,output]
    exact hg _
  · simp
  intro z a _
  simp [trace,L,InspectionLift.width]

theorem realize {t : Finset ℕ} (ht : t ⊆ s) (hc : t.card = k + 2)
    (hk : k < m) (hs : ∀ i ∈ s, i ≤ m) (u : ℕ → ℝ) :
    Attains m k s u (m.choose k) ((m-1).choose k) (2 * |remainder t Nat.cast u|) := by
  have hv := nat_inj t
  have h := attain (side_law hv hc (d := 1) (by simp))
    (side_law hv hc (d := -1) (by simp)) hk hs
    (f := Subtype.val) (g := Subtype.val) (fun x => ht x.property) (fun y => ht y.property)
    (side_agree hv hc) u
  rwa [side_contrast,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h

theorem maximal (hk : k < m) (hs : ∀ i ∈ s, i ≤ m) (hc : k + 2 ≤ s.card) (u : ℕ → ℝ) :
    ∃ t ⊆ s, t.card = k + 2 ∧
      Attains m k s u (m.choose k) ((m-1).choose k) (2 * |remainder t Nat.cast u|) ∧
      ∀ n r d, Attains m k s u n r d → d ≤ 2 * |remainder t Nat.cast u| := by
  obtain ⟨t,ht,he,hu⟩ := optimum (nat_inj s) hc u
  exact ⟨t,ht,he,realize ht he hk hs u,fun _ _ _ h => upper h ((hu _).mpr le_rfl) (abs_nonneg _)⟩

end Mettapedia.Combinatorics.WitnessRigidity.MomentLift
