import MettapediaFourColor.LocalVertexKempe

/-!
# List colouring on a set of vertices

A minimal uncolourable set uses every available name at each
vertex on at least one of its neighbours in the set. Restricting
a list after fixing a neighbour preserves the full witness.
-/
namespace FourColor.Augment.Local.Port.Ring
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
local instance (V : Type) : DecidableEq V := Classical.typeDecidableEq V

variable {V : Type} {G : SimpleGraph V} {S T : Finset V} {L : V → Finset Ink} {x y : V}

def near (G : SimpleGraph V) (S : Finset V) (x : V) := S.filter fun y => G.Adj x y

theorem mem_near : y ∈ near G S x ↔ y ∈ S ∧ G.Adj x y := Finset.mem_filter

theorem near_mono (h : T ⊆ S) (v : V) : near G T v ⊆ near G S v :=
  fun _ m => mem_near.mpr ⟨h (mem_near.mp m).1,(mem_near.mp m).2⟩

def Allows (G : SimpleGraph V) (S : Finset V) (L : V → Finset Ink) :=
  ∃ p : V → Ink, (∀ v ∈ S, p v ∈ L v) ∧
    ∀ ⦃v w⦄, v ∈ S → w ∈ S → G.Adj v w → p v ≠ p w

structure Critical (G : SimpleGraph V) (S : Finset V) (L : V → Finset Ink) : Prop where
  bad : ¬ Allows G S L
  small : ∀ T ⊆ S, T ≠ S → Allows G T L

theorem critical (h : ¬ Allows G S L) : ∃ T ⊆ S, Critical G T L := by
  let candidates := S.powerset.filter fun T => ¬ Allows G T L
  have mem (T : Finset V) : T ∈ candidates ↔ T ⊆ S ∧ ¬ Allows G T L := by simp [candidates]
  obtain ⟨T,ht,least⟩ := candidates.exists_min_image Finset.card ⟨S,(mem _).mpr ⟨by rfl,h⟩⟩
  obtain ⟨ts,bad⟩ := (mem _).mp ht
  refine ⟨T,ts,bad,?_⟩
  intro U ut ne
  by_contra f
  exact ne (Finset.eq_of_subset_of_card_le ut (least _ ((mem _).mpr ⟨ut.trans ts,f⟩)))

theorem add_one {p : V → Ink} {c : Ink} (name : c ∈ L x)
    (ok : ∀ v ∈ S, v ≠ x → p v ∈ L v)
    (edge : ∀ ⦃v w⦄, v ∈ S → v ≠ x → w ∈ S → w ≠ x → G.Adj v w → p v ≠ p w)
    (avoids : ∀ v ∈ S, G.Adj x v → c ≠ p v) : Allows G S L := by
  refine ⟨fun v => if v = x then c else p v,?_,?_⟩
  · intro v hv
    dsimp only
    split
    · subst v
      exact name
    exact ok _ hv ‹_›
  intro v w hv hw e
  dsimp only
  split_ifs with a b b
  · exact False.elim (e.ne (a.trans b.symm))
  · exact avoids _ hw (a ▸ e)
  · exact (avoids _ hv (b ▸ e.symm)).symm
  exact edge hv a hw b e

theorem Critical.tight (h : Critical G S L) (hx : x ∈ S) :
    (L x).card ≤ (near G S x).card := by
  obtain ⟨p,ok,edges⟩ := h.small (S.erase x) (Finset.erase_subset _ _)
    (fun eq => Finset.notMem_erase x S (eq.symm ▸ hx))
  have sub : L x ⊆ (near G S x).image p := by
    intro c hc
    by_contra missing
    apply h.bad
    apply add_one (p := p) hc
    · exact fun v m ne => ok _ (Finset.mem_erase.mpr ⟨ne,m⟩)
    · exact fun _ _ m i n j => edges (Finset.mem_erase.mpr ⟨i,m⟩)
        (Finset.mem_erase.mpr ⟨j,n⟩)
    exact fun v mv e eq => missing (Finset.mem_image.mpr ⟨v,mem_near.mpr ⟨mv,e⟩,eq.symm⟩)
  exact (Finset.card_le_card sub).trans Finset.card_image_le

def fix (G : SimpleGraph V) (L : V → Finset Ink) (x : V) (c : Ink) (v : V) :=
  if G.Adj x v then (L v).erase c else L v

theorem fixed {c : Ink} (name : c ∈ L x) (small : Allows G (S.erase x) (fix G L x c)) :
    Allows G S L := by
  obtain ⟨p,ok,edge⟩ := small
  apply add_one (p := p) name
  · intro v mv ne
    have := ok _ (Finset.mem_erase.mpr ⟨ne,mv⟩)
    unfold fix at this
    split at this
    · exact (Finset.mem_erase.mp this).2
    exact this
  · exact fun _ _ m i n j => edge (Finset.mem_erase.mpr ⟨i,m⟩) (Finset.mem_erase.mpr ⟨j,n⟩)
  intro v mv e
  have h := ok _ (Finset.mem_erase.mpr ⟨e.ne.symm,mv⟩)
  rw [fix,ite_eq_left e] at h
  exact (Finset.mem_erase.mp h).1.symm

end
end FourColor.Augment.Local.Port.Ring
