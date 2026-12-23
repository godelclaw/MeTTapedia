import Mettapedia.Combinatorics.WitnessRigidity.InspectionLiftFacets
import Mettapedia.Combinatorics.WitnessRigidity.InspectionLiftDeletion

/-!
# All size-k inspections as single deletions, with exact cost per label
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
open LocalCertificate
variable {W I : Type*} [Fintype W] [DecidableEq W] {k : ℕ}
variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {f : X → W → Bool} {g : Y → W → Bool}
def small (hk : k < Fintype.card W) : Layout W (Facet W k) :=
  build Subtype.val (avoids hk)

theorem width (hk : k < Fintype.card W) (a : W) :
    ((small hk).route a).card = (Fintype.card W - 1).choose k := missing a

def Small (k : ℕ) (p : X → ℝ) (q : Y → ℝ) (f : X → W → Bool) (g : Y → W → Bool) :=
  ∀ s : Finset W, s.card ≤ k → Compatible p q f g s

omit [Fintype W] [DecidableEq W] in
theorem downward {s t : Finset W} (hp : Law p) (hq : Law q)
    (ht : Compatible p q f g t) (hst : s ⊆ t) : Compatible p q f g s := by
  obtain ⟨π,hπ,ha⟩ := (compatible_iff hp hq t).mp ht
  exact (compatible_iff hp hq s).mpr ⟨π,hπ,fun x y h a ha' => ha x y h a (hst ha')⟩

theorem small_iff (hp : Law p) (hq : Law q) (hk : k < Fintype.card W) :
    Deletions (tensor p (noise (small hk))) (tensor q (noise (small hk)))
      (lifted (small hk) f) (lifted (small hk) g) ↔ Small k p q f g := by
  refine (realize Subtype.val (avoids hk) (f := f) (g := g) hp hq).trans ?_
  constructor
  · intro h s hs
    obtain ⟨i,hi⟩ := extend k hk.le hs
    exact downward hp hq (h i) hi
  exact fun h i => h i.val (mem_powersetCard.mp i.property).2.le

theorem incomplete (hk : k < Fintype.card W) {s : Finset W} (hs : s.card ≤ k) :
    s.biUnion (small hk).route ≠ univ := by
  obtain ⟨i,hi⟩ := extend k hk.le hs
  intro he
  have hh : i ∈ s.biUnion (small hk).route := by rw [he]; exact mem_univ _
  obtain ⟨a,ha,hr⟩ := mem_biUnion.mp hh
  exact (mem_filter.mp hr).2 (hi ha)

theorem no_cover (hk : k < Fintype.card W)
    (p : X → ℝ) (q : Y → ℝ) (f : X → W → Bool) (g : Y → W → Bool) :
    ¬ CompletionMoment.Exposes (tensor p (noise (small hk))) (tensor q (noise (small hk)))
      (lifted (small hk) f) (lifted (small hk) g)
      (trace (small hk)) (CompletionMoment.unit (valid (small hk))) k := by
  rintro ⟨z,_,s,hs,_,hh⟩
  exact incomplete hk hs hh

end Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
