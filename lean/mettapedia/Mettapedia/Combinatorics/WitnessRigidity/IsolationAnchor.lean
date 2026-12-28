import Mettapedia.Combinatorics.WitnessRigidity.LabelSharp
import Mettapedia.Combinatorics.WitnessRigidity.ProbeDecision

/-!
# Exact-one success and a single common witness
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead ProbeProjection LabelCover
open scoped Classical

noncomputable section

variable {X Y K L : Type*}

/-- A successful index isolates exactly one satisfying witness. -/
def Success (R : Y → Prop) (F : K → Finset Y) (k : K) :=
  ∃! y, R y ∧ y ∈ F k

def Valid (R : X → Y → Prop) (F : K → Finset Y) :=
  ∀ x, (∃ y, R x y) → ∃ k, Success (R x) F k

def Alone (R : Y → Prop) (d : Y) := ∀ y, R y ↔ y = d

theorem alone_success {R : Y → Prop} {d : Y} (h : Alone R d) (F : K → Finset Y) (k : K) :
    Success R F k ↔ d ∈ F k := by
  constructor
  · rintro ⟨y,⟨hy,hf⟩,_⟩
    rwa [← (h y).mp hy]
  · exact fun hd => ⟨d,⟨(h d).mpr rfl,hd⟩,fun y hy => (h y).mp hy.1⟩

theorem shared_success {R : Y → Prop} {d : Y} {F : K → Finset Y} {k : K}
    (hd : R d) (hk : d ∈ F k) :
    Success R F k ↔ ¬ ∃ y ∈ F k, y ≠ d ∧ R y := by
  constructor
  · rintro ⟨z,_,hz⟩ ⟨y,hy,hne,hr⟩
    exact hne ((hz y ⟨hr,hy⟩).trans (hz d ⟨hd,hk⟩).symm)
  · intro hn
    refine ⟨d,⟨hd,hk⟩,?_⟩
    rintro y ⟨hr,hy⟩
    by_contra he
    exact hn ⟨y,hy,he,hr⟩

/-- Assume a solution d on every input, unique on positives. A Boolean
decoder for every successful index exists exactly if every filter containing
d also contains another solution on each negative. -/
theorem decoder_iff {I : Type*} {P : Bits I → Prop} {R : Bits I → Y → Prop}
    {d : Y} (F : K → Finset Y) (hp : ∃ x, P x) (hd : ∀ x, R x d)
    (hu : ∀ x, P x → Alone (R x) d) :
    (∃ yes, Decodes (fun x => Success (R x) F) yes P) ↔
      ∀ x, ¬ P x → ∀ k, d ∈ F k → ∃ y ∈ F k, y ≠ d ∧ R x y := by
  obtain ⟨u,hp⟩ := hp
  rw [decodes_iff]
  constructor
  · intro h x hn k hk
    by_contra he
    exact hn (h u x k ((alone_success (hu u hp) F k).mpr hk)
      ((shared_success (hd x) hk).mpr he) hp)
  · intro h x y k hx hy hx'
    by_contra hn
    have hk := (alone_success (hu x hx') F k).mp hx
    exact (shared_success (hd y) hk).mp hy (h y hn k hk)

def extend (d : Y) (g : Y → L) (A : L → Prop) (y : Y) :=
  y = d ∨ A (g y)

theorem extend_alone {A : L → Prop} (d : Y) (g : Y → L) (ha : ¬ ∃ a, A a) :
    Alone (extend d g A) d := by
  intro y
  exact or_iff_left (fun h => ha ⟨_,h⟩)

theorem decode {g : Y → L} {d : Y} {F : K → Finset Y}
    (h : Complete g F d) {A : L → Prop} {k : K}
    (hs : Success (extend d g A) F k) :
    d ∈ F k ↔ ¬ ∃ a, A a := by
  constructor
  · rintro hk ⟨a,ha⟩
    obtain ⟨y,hy,hne,he⟩ := h k hk a
    exact (shared_success (d := d) (Or.inl rfl) hk).mp hs
      ⟨y,hy,hne,Or.inr (he.symm ▸ ha)⟩
  · exact fun hn => (alone_success (extend_alone d g hn) F k).mp hs

/-- Testing single labels already forces the full coverage condition. -/
theorem complete_iff_decode (g : Y → L) (F : K → Finset Y) (d : Y) :
    Complete g F d ↔ ∀ (A : L → Prop) k, Success (extend d g A) F k →
      (d ∈ F k ↔ ¬ ∃ a, A a) := by
  refine ⟨fun h _ _ hs => decode h hs,?_⟩
  intro h k hk a
  by_contra he
  have hs : Success (extend d g (fun b => b = a)) F k := by
    apply (shared_success (d := d) (Or.inl rfl) hk).mpr
    rintro ⟨y,hy,hne,hy'⟩
    exact he ⟨y,hy,hne,Or.resolve_left hy' hne⟩
  exact (h _ _ hs).mp hk ⟨a,rfl⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
