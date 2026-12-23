import Mettapedia.Combinatorics.WitnessRigidity.InspectionLiftRegion

/-!
# Which original observations survive each deletion?
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
open LocalCertificate
variable {W I : Type*} [Fintype W] [DecidableEq W] (L : Layout W I)
variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {f : X → W → Bool} {g : Y → W → Bool}
variable [Fintype I] [DecidableEq I]
omit [Fintype W] [DecidableEq W] in
theorem deletion_iff {a : X → Reading W I} {b : Y → Reading W I}
    (hp : Law p) (hq : Law q) :
    Deletions p q a b ↔ ∀ i, Compatible p q a b (univ.erase i) := by
  apply forall_congr' fun i => ?_
  rw [equal_iff hp.nn hq.nn,compatible_iff hp hq]
  refine exists_congr fun π => and_congr_right fun _ => ?_
  constructor
  · intro h x y he j hj
    exact congrFun (h x y he) ⟨j,(mem_erase.mp hj).1⟩
  intro h x y he
  funext j
  exact h x y he j.val (mem_erase.mpr ⟨j.property,mem_univ _⟩)

theorem deletion (hp : Law p) (hq : Law q) :
    Deletions (tensor p (noise L)) (tensor q (noise L)) (lifted L f) (lifted L g) ↔
      ∀ i : I, Compatible p q f g (complete L (univ.erase i)) := by
  refine (deletion_iff (a := lifted L f) (b := lifted L g)
    (tensor_law hp (noise_law L)) (tensor_law hq (noise_law L))).trans ?_
  apply forall_congr'
  intro i
  exact same L (f := f) (g := g) hp hq (univ.erase i)

omit [DecidableEq W] in
theorem survives (i : I) (a : W) :
    a ∈ complete L (univ.erase i) ↔ i ∉ L.route a := by
  rw [active,subset_erase,and_iff_right (subset_univ _)]

variable (F : I → Finset W) (hF : ∀ a, ∃ i, a ∉ F i)

def build (h : ∀ a, ∃ i, a ∉ F i) : Layout W I where
  route a := univ.filter (fun i => a ∉ F i)
  live a := by simpa [Finset.Nonempty] using h a

theorem realization (i : I) : complete (build F hF) (univ.erase i) = F i := by
  ext a
  rw [survives]
  simp [build]

theorem realize (hp : Law p) (hq : Law q) :
    Deletions (tensor p (noise (build F hF))) (tensor q (noise (build F hF)))
      (lifted (build F hF) f) (lifted (build F hF) g) ↔
        ∀ i, Compatible p q f g (F i) := by
  rw [deletion _ hp hq]
  apply forall_congr'
  intro i
  rw [realization]

end Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
