import Mettapedia.Combinatorics.WitnessRigidity.LabelSuccinct
import Mettapedia.Combinatorics.WitnessRigidity.Priced

/-!
# Minimal generators are exactly the indispensable priced representatives
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead LabelCover
open scoped Classical

noncomputable section

variable {X Y K : Type*} [PartialOrder X] {s : Finset X} {d : Y}
variable {F : K → Finset Y} {R : X → Y → Prop}

def generates (s : Finset X) (x : X) := ∃ a ∈ s, a ≤ x

def basis (s : Finset X) := s.filter (fun a => ∀ b ∈ s, b ≤ a → b = a)

theorem mem_basis {a : X} :
    a ∈ basis s ↔ a ∈ s ∧ ∀ b ∈ s, b ≤ a → b = a := mem_filter

theorem basis_subset (s : Finset X) : basis s ⊆ s := filter_subset _ _

theorem basis_forced {a x : X} (ha : a ∈ basis s) (hx : generates s x) (h : x ≤ a) :
    x = a := by
  obtain ⟨b,hb,he⟩ := hx
  obtain rfl := (mem_basis.mp ha).2 b hb (he.trans h)
  exact le_antisymm h he

theorem basis_covers (s : Finset X) :
    Priced.Covers (· ≤ ·) (fun _ _ => (0 : ℕ)) s (basis s) := by
  obtain ⟨u,hu,hc,hp⟩ := Priced.private_cover (· ≤ ·) (fun _ _ => (0 : ℕ)) s
  apply hc.trans
  apply Priced.Covers.of_subset
  intro a ha
  obtain ⟨x,hx,h⟩ := hp a ha
  refine mem_basis.mpr ⟨hu ha,fun b hb he => ?_⟩
  obtain ⟨c,hc,hb',_⟩ := hc b hb b le_rfl
  have heq := h c hc ((hb'.trans he).trans hx) le_rfl
  exact le_antisymm he (heq ▸ hb')

theorem basis_exact {u : Finset X} (hu : u ⊆ s) :
    Priced.Covers (· ≤ ·) (fun _ _ => (0 : ℕ)) s u ↔ basis s ⊆ u := by
  refine ⟨fun h a ha => ?_,fun h => (basis_covers s).trans (Priced.Covers.of_subset h)⟩
  obtain ⟨b,hb,hle,_⟩ := h a (basis_subset s ha) a le_rfl
  exact (mem_basis.mp ha).2 b (hu hb) hle ▸ hb

theorem generators_iff {x : X} : generates s x ↔ ∃ a : ↥(basis s), a.val ≤ x := by
  constructor
  · rintro ⟨b,hb,he⟩
    obtain ⟨a,ha,hle,_⟩ := basis_covers s b hb x he
    exact ⟨⟨a,ha⟩,hle⟩
  rintro ⟨a,ha⟩
  exact ⟨a.val,basis_subset s a.property,ha⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
