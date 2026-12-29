import Mettapedia.Combinatorics.WitnessRigidity.Priced
import Mettapedia.Combinatorics.WitnessRigidity.IsolationAnchor

/-!
# Which menus let every isolating answer decide every budget test?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced
open Finset CrossRead Isolation LabelCover
open scoped Classical

noncomputable section

variable {W X P Y K : Type*} [Preorder P] {R : W → X → Prop} {p : W → X → P}
variable {s : Finset W} {F : K → Finset Y} {d : Y} {A : Y → Finset W}
variable {allowed : Finset W → Prop} {C : Finset (Finset W)}

def Models (R : W → X → Prop) (p : W → X → P) (d : Y) (A : Y → Finset W)
    (x : X) (b : P) (y : Y) := y = d ∨ Within R p (A y) x b

def Reveals (R : W → X → Prop) (p : W → X → P) (s : Finset W)
    (F : K → Finset Y) (d : Y) (A : Y → Finset W) :=
  ∀ x b k, Success (Models R p d A x b) F k → (d ∈ F k ↔ ¬ Within R p s x b)

theorem within_union {U : Finset Y} {x : X} {b : P} :
    Within R p (U.biUnion A) x b ↔ ∃ y ∈ U, Within R p (A y) x b := by
  constructor
  · rintro ⟨w,hw,hx,hb⟩
    obtain ⟨y,hy,hw⟩ := mem_biUnion.mp hw
    exact ⟨y,hy,w,hw,hx,hb⟩
  rintro ⟨y,hy,w,hw,hx,hb⟩
  exact ⟨w,mem_biUnion.mpr ⟨y,hy,hw⟩,hx,hb⟩

/-- Each column containing the common point must offer a complete
representative family through its other points. -/
theorem reveals_iff (ha : ∀ y, A y ⊆ s) :
    Reveals R p s F d A ↔
      ∀ k, d ∈ F k → Covers R p s (((F k).erase d).biUnion A) := by
  constructor
  · intro h k hk
    apply covers_iff.mpr
    intro x b hb
    rw [within_union]
    by_contra hn
    have hs : Success (Models R p d A x b) F k := by
      apply (shared_success (d := d) (Or.inl rfl) hk).mpr
      rintro ⟨y,hy,hne,he⟩
      exact hn ⟨y,mem_erase.mpr ⟨hne,hy⟩,Or.resolve_left he hne⟩
    exact (h x b k hs).mp hk hb
  intro h x b k hs
  constructor
  · intro hk hb
    obtain ⟨y,hy,he⟩ := within_union.mp (covers_iff.mp (h k hk) x b hb)
    obtain ⟨hne,hf⟩ := mem_erase.mp hy
    exact (shared_success (d := d) (Or.inl rfl) hk).mp hs ⟨y,hf,hne,Or.inr he⟩
  intro hn
  obtain ⟨y,⟨hy,hk⟩,_⟩ := hs
  have he : y = d := Or.resolve_right hy fun h' => hn
    (covers_iff.mp (Covers.of_subset (ha y)) x b h')
  rwa [← he]

end

end Mettapedia.Combinatorics.WitnessRigidity.Priced
