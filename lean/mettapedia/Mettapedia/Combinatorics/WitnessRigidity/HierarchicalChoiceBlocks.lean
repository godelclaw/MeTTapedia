import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceCuts

/-!
# The two partitions at an answer split
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Finset
open scoped Classical
variable {X Y P : Type*} [LinearOrder P]
variable {d : X → X → P} {e : Y → Y → P} {R : X → Y → Prop}
variable {s : Set X} {t : Finset Y} {a : P}


variable {x u z : X} {y v : Y}

def cell (d : X → X → P) (e : Y → Y → P) (a : P) (t : Finset Y) (y : Y) :=
  t.filter (Together d e a y)

theorem swap (hd : Sym d) (h : Close d a x u) : Close d a u x :=
  h.imp Eq.symm (fun h => (hd u x).trans_lt h)

theorem flip (he : Sym e) (h : Together d e a y v) : Together d e a v y := by
  rcases h with h|⟨x,u,hu,hl,h⟩
  · exact Or.inl h.symm
  exact Or.inr ⟨x,u,hu,hl,(he v y).trans_le h⟩

theorem same_block (hd : Sym d) (hc : Chain (Close d a)) (h : Close d a x u) :
    block d a s x = block d a s u := by
  ext z
  exact ⟨fun hz => ⟨hz.1,hc _ _ _ (swap hd h) hz.2⟩,
    fun hz => ⟨hz.1,hc _ _ _ h hz.2⟩⟩

theorem same_cell (he : Sym e) (hc : Cuts d e) (h : Together d e a y v) :
    cell d e a t y = cell d e a t v := by
  ext z
  simp only [cell,mem_filter]
  exact ⟨fun hz => ⟨hz.1,joint hc a _ _ _ (flip he h) hz.2⟩,
    fun hz => ⟨hz.1,joint hc a _ _ _ h hz.2⟩⟩

theorem own (hx : x ∈ s) (d : X → X → P) (a : P) : x ∈ block d a s x :=
  ⟨hx,Or.inl rfl⟩

theorem self (hy : y ∈ t) (d : X → X → P) (e : Y → Y → P) (a : P) :
    y ∈ cell d e a t y := mem_filter.mpr ⟨hy,Or.inl rfl⟩

theorem proper (he : Sym e) (hc : Cuts d e)
    (ha : ∃ y ∈ t, ∃ v ∈ t, y ≠ v ∧ e y v = a) (w : Y) :
    (cell d e a t w).card < t.card := by
  refine card_lt_card ⟨filter_subset _ _,?_⟩
  intro h
  obtain ⟨y,hy,v,hv,hn,rfl⟩ := ha
  have hh := joint hc _ _ _ _ (flip he (mem_filter.mp (h hy)).2) (mem_filter.mp (h hv)).2
  obtain ⟨_,_,_,hl,hu⟩ := hh.resolve_left hn
  exact hl.not_ge hu

end Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
