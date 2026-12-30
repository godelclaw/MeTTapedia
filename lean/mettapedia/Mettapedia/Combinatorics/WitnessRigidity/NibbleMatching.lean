import Mettapedia.Combinatorics.WitnessRigidity.NibbleInvariant

/-!
# Accepting isolated marks preserves the matching invariant
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Nibble
open Finset PromiseDepth Concentration Real
open scoped Classical

noncomputable section

variable {V E X Y : Type} {H : E → Finset V} {v u : V} {e f : E}
variable {S L U : Finset V} {A B R : Finset E} {k t j n l : ℕ}
variable {D δ ρ h a b x y ε p z η : ℝ} {μ : X → ℝ} {F : X → Finset V}


variable [Fintype E] {w : E → Bool}
variable {R : Finset E}


def Matching (H : E → Finset V) (R : Finset E) :=
  ∀ e ∈ R, ∀ f ∈ R, e ≠ f → Disjoint (H e) (H f)

structure Valid (H : E → Finset V) (R : Finset E) (L : Finset V) : Prop where
  match_edges : Matching H R
  clear : ∀ e ∈ R, Disjoint (H e) L

def wins (H : E → Finset V) (L : Finset V) (w : E → Bool) :=
  (offered H L w).filter fun e => ∀ f ∈ offered H L w, e ≠ f → Disjoint (H e) (H f)

def collect (H : E → Finset V) (L : Finset V) (R : Finset E) (w : E → Bool) :=
  R ∪ wins H L w

theorem wins_sub : wins H L w ⊆ offered H L w := filter_subset ..

theorem wins_live (he : e ∈ wins H L w) : H e ⊆ L := (offered_mem.mp (wins_sub he)).1

theorem wins_mark (he : e ∈ wins H L w) : w e = true := (offered_mem.mp (wins_sub he)).2

theorem Valid.update (h : Valid H R L) (w : E → Bool) :
    Valid H (collect H L R w) (rest H L w) := by
  constructor
  · intro e he f hf hne
    rcases mem_union.mp he with he|he <;> rcases mem_union.mp hf with hf|hf
    · exact h.match_edges _ he _ hf hne
    · exact (h.clear _ he).mono_right (wins_live hf)
    · exact ((h.clear _ hf).mono_right (wins_live he)).symm
    exact (mem_filter.mp he).2 f (wins_sub hf) hne
  intro e he
  rcases mem_union.mp he with he|he
  · exact (h.clear _ he).mono_right sdiff_subset
  exact disjoint_left.mpr fun v hv h => (mem_sdiff.mp h).2
    (mem_biUnion.mpr ⟨_,wins_sub he,hv⟩)

theorem Valid.count (h : Valid H R L) (g : Regular H k D δ) (w : E → Bool) :
    (collect H L R w).card = R.card + (wins H L w).card := by
  apply card_union_of_disjoint
  apply disjoint_left.mpr
  intro e he hw
  obtain ⟨v,hv⟩ := card_pos.mp (g.size.trans_eq (g.width e).symm)
  exact disjoint_left.mp (h.clear _ he) hv (wins_live hw hv)

end

end Mettapedia.Combinatorics.WitnessRigidity.Nibble
