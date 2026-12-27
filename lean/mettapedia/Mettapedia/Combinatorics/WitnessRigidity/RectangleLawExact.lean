import Mettapedia.Combinatorics.WitnessRigidity.RectangleLawNormalize

/-!
# Four cut families suffice for simultaneous control of both errors
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open Finset JointTest
open scoped Classical

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

noncomputable section

variable {C : Type*} {u : X → C} {v : Y → C} {e : X × Y → Prop}
variable {r s l k m : ℝ} {a : X → ℝ} {b : Y → ℝ}

theorem Tests.cell (h : Tests p q u v e r s) (hp : Law p) (hq : Law q)
    (hl : 0 ≤ l) (hk : 0 ≤ k) (a : X → ℝ) (b : Y → ℝ) :
    ∃ z, l * (bit (outside u v) z - r) + k * (bit (inside u v e) z - s)
      - (a z.1 + b z.2) + (mean p a + mean q b) ≤ 0 := by
  let _ := inhabited hp
  let _ := inhabited hq
  let cost := fun z => l * bit (outside u v) z + k * bit (inside u v e) z
  let gap (z : X × Y) := a z.1 + b z.2 - cost z
  obtain ⟨z,_,hz⟩ := exists_max_image univ gap univ_nonempty
  have hd : Dual u v e l k (a - fun _ => gap z) (-b) := by
    intro x y
    have := hz (x,y) (mem_univ _)
    change a x + b y - cost (x,y) ≤ gap z at this
    change a x - gap z - -b y ≤ cost (x,y)
    linarith
  have hh := h.bound hp hq hl hk hd
  rw [mean_sub,mean_const hp,negate] at hh
  unfold gap cost at hh
  exact ⟨z,by linarith⟩

/-- For any finite laws, public maps and interior error relation these
four tests describe the entire upper closure of attainable error pairs. -/
theorem fits_iff (hp : Law p) (hq : Law q) :
    Fits p q u v e r s ↔ Tests p q u v e r s := by
  refine ⟨fun h => h.tests hp hq,?_⟩
  intro h
  let loss : Bool → X × Y → ℝ := fun i =>
    if i then bit (outside u v) - (fun _ : X × Y => r)
    else bit (inside u v e) - (fun _ : X × Y => s)
  have ex : ∃ π, Joint p q π ∧ ∀ i, mean π (loss i) ≤ 0 := by
    apply (joint_iff hp).mpr
    rintro g ⟨S,w,hw,hz,hg⟩ a b
    obtain ⟨z,hz'⟩ := h.cell hp hq (hw true) (hw false) a b
    refine ⟨z,?_⟩
    rw [price,← hg z,sum_subset (subset_univ S) (fun i _ hi => by rw [hz i hi,zero_mul]),
      Fintype.sum_bool]
    exact hz'
  obtain ⟨π,hπ,hi⟩ := ex
  have ht := hi true
  have hf := hi false
  simp [loss,mean_sub,mean_const (hπ.law hp)] at ht hf
  exact ⟨π,hπ,ht,hf⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
