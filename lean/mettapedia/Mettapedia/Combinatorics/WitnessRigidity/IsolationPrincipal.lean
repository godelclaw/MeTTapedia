import Mettapedia.Combinatorics.WitnessRigidity.IsolationDirected

/-!
# Normal form for the existence of directed certificates on an individual list
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead LabelCover
open scoped Classical

noncomputable section

variable {X Y K : Type*} [PartialOrder X] {s : Finset X} {d : Y}
variable {F : K → Finset Y} {R : X → Y → Prop}

def principal (s : Finset X) (d : Y) (g : Y → Option ↥(basis s)) (x : X) (y : Y) :=
  y = d ∨ ∃ a : ↥(basis s), g y = some a ∧ a.val ≤ x

theorem principal_support (s : Finset X) (d : Y) (g : Y → Option ↥(basis s)) :
    Supported s (principal s d g) d := by
  refine ⟨fun _ => Or.inl rfl,?_,?_⟩
  · intro x y hy h
    obtain ⟨a,_,he⟩ := Or.resolve_left h hy
    exact generators_iff.mpr ⟨a,he⟩
  intro y hy x z hx hz
  obtain ⟨a,ha,hle⟩ := Or.resolve_left hx hy
  obtain ⟨b,hb,hb'⟩ := Or.resolve_left hz hy
  obtain rfl := Option.some.inj (ha.symm.trans hb)
  exact ⟨a.val,hle,hb',Or.inr ⟨a,ha,le_rfl⟩⟩

theorem principal_decodes {g : Y → Option ↥(basis s)} (hg : Spans g F d)
    {x : X} {k : K} (hk : Success (principal s d g x) F k) :
    d ∈ F k ↔ ¬ generates s x := by
  constructor
  · intro hd hx
    obtain ⟨a,ha⟩ := generators_iff.mp hx
    obtain ⟨y,hy,hn,he⟩ := hg k hd a
    exact (shared_success (d := d) (Or.inl rfl) hd).mp hk
      ⟨y,hy,hn,Or.inr ⟨a,he,ha⟩⟩
  intro hn
  exact (alone_success ((principal_support s d g).alone hn) F k).mp hk

theorem directed_iff (hp : ∃ x, ¬ generates s x) :
    (∃ R : X → Y → Prop, Supported s R d ∧ Determines s R F) ↔
      ∃ g : Y → Option ↥(basis s), Spans g F d := by
  refine ⟨fun ⟨_,h,hf⟩ => h.spans hp hf,fun ⟨g,hg⟩ => ?_⟩
  exact ⟨_,principal_support s d g,fun k => d ∈ F k,fun _ _ => principal_decodes hg⟩

theorem directed_capacity [Fintype K] [Fintype Y] (hp : ∃ x, ¬ generates s x)
    (hs : (basis s).Nonempty) :
    (∀ F : K → Finset Y, ∃ d, ∃ R : X → Y → Prop, Supported s R d ∧ Determines s R F) ↔
      Fintype.card K * (basis s).card < Fintype.card Y := by
  have : Nonempty ↥(basis s) := Finset.nonempty_coe_sort.mpr hs
  rw [← Fintype.card_coe,← post_iff]
  constructor
  · intro h F
    obtain ⟨d,h⟩ := h F
    obtain ⟨g,hg⟩ := (directed_iff hp).mp h
    exact ⟨_,d,hg.total (Classical.arbitrary _)⟩
  intro h F
  obtain ⟨f,d,hf⟩ := h F
  refine ⟨d,(directed_iff hp).mpr ⟨some ∘ f,fun k hk a => ?_⟩⟩
  obtain ⟨y,hy,hn,he⟩ := hf k hk a
  exact ⟨y,hy,hn,congrArg some he⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
