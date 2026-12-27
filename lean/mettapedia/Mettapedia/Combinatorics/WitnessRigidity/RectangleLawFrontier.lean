import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawLocal

/-!
# The exact error region from the observed histograms
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open Finset JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

noncomputable section

variable {C S : Type*} {u : X → C} {v : Y → C} {f : X → S} {g : Y → S}
variable {r s : ℝ}

def variation (p : X → ℝ) (q : Y → ℝ) (f : X → S) (g : Y → S) :=
  pressure p q (fun _ => ()) (fun _ => ()) f g () - 1

theorem variation_iff (hp : Law p) (hq : Law q) :
    Cuts p q (outside f g) r ↔ variation p q f g ≤ r := by
  let a := fun _ : X => ()
  let b := fun _ : Y => ()
  have h := local_iff (u := a) (v := b) (f := f) (g := g) (r := r) hp hq ()
  have h₀ : part p a () = p := by ext; simp [part,a]
  have h₁ : part q b () = q := by ext; simp [part,b]
  have h₂ : size q b () = 1 := by simp [size,mean,b,bit,hq.total]
  rw [h₀,h₁,h₂] at h
  exact h.trans sub_le_iff_le_add.symm

def jointLabel (u : X → C) (f : X → S) (x : X) := (u x,f x)

omit [Fintype X] [Fintype Y] in
theorem joint_bad (u : X → C) (v : Y → C) (f : X → S) (g : Y → S) :
    either u v (outside f g) = outside (jointLabel u f) (jointLabel v g) := by
  funext z
  apply propext
  simp only [either,outside,jointLabel,Ne,Prod.mk.injEq]
  tauto

/-- Only the histograms of the two observable pairs are needed. The
signature may itself be a function on an infinite catalogue of tests. -/
theorem frontier (hp : Law p) (hq : Law q) (hs : 0 ≤ s) :
    Fits p q u v (outside f g) r s ↔
      variation p q u v ≤ r ∧
      (∀ c, pressure p q u v f g c ≤ 1+s) ∧
      variation p q (jointLabel u f) (jointLabel v g) ≤ r+s ∧
      ∀ c, 2 * pressure p q u v f g c ≤ r+2*s + size p u c + size q v c := by
  have hh : Cuts p q (inside u v (outside f g)) s ↔
      ∀ c, pressure p q u v f g c ≤ 1+s :=
    (flux_iff hp hq hs).symm.trans (price_iff hp hq hs)
  rw [fits_iff hp hq,← variation_iff hp hq,← hh,← variation_iff hp hq,← joint_bad]
  constructor
  · intro h
    refine ⟨h.outer,h.inner,h.both,fun c => ?_⟩
    linarith [(local_iff hp hq c).mp (h.sector c)]
  · rintro ⟨h₀,h₁,h₂,h₃⟩
    refine ⟨h₀,h₁,h₂,fun c => (local_iff hp hq c).mpr ?_⟩
    linarith [h₃ c]

end

end Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
