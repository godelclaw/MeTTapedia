import Mettapedia.Combinatorics.WitnessRigidity.SelectiveBankExistence

/-!
# Named witnesses for individual arcs and tuple occurrences
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation
open scoped Classical

noncomputable section

variable {I W : Type*} [Fintype I] {G : I → I → Prop} {x : Bits I}
variable {m h r : ℕ}

open ArcSample (Arc)

def events (G : I → I → Prop) (x : Bits I) :=
  univ.filter (fun e : Arc G => e.val ∈ conflicts G x)

theorem mem_events {e : Arc G} :
    e ∈ events G x ↔ x e.val.1 = true ∧ x e.val.2 = true := by
  have he := mem_arcs.mp e.property
  have hh : e.val ∈ conflicts G x ↔
      G e.val.1 e.val.2 ∧ x e.val.1 = true ∧ x e.val.2 = true := conflict
  simp [events,hh,he]

theorem events_card (G : I → I → Prop) (x : Bits I) :
    (events G x).card = (conflicts G x).card := by
  apply card_bij (fun e _ => e.val)
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun _ _ _ _ => Subtype.ext
  exact fun e he => ⟨⟨e,mem_arcs.mpr (mem_filter.mp he).2.1⟩,
    mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩

abbrev Cell (G : I → I → Prop) (m h : ℕ) :=
  Arc G ⊕ (Fin (width m) × Fin (slots m h))

abbrev Names (G : I → I → Prop) (m h : ℕ) := Option (Cell G m h)

variable {b : Bank (Arc G) m h} {e : Names G m h ↪ W}

def uses (b : Bank (Arc G) m h) (i : I) : Cell G m h → Prop
  | .inl a => i = a.val.1 ∨ i = a.val.2
  | .inr p => ∃ j, i = (b p.1 p.2 j).val.1 ∨ i = (b p.1 p.2 j).val.2

def active (b : Bank (Arc G) m h) (x : Bits I) (c : Cell G m h) :=
  ∀ i, uses b i c → x i = true

def holds (b : Bank (Arc G) m h) (e : Names G m h ↪ W) (x : Bits I) (w : W) :=
  w = e none ∨ ∃ c, w = e (some c) ∧ active b x c

@[simp] theorem named (c : Cell G m h) :
    holds b e x (e (some c)) ↔ active b x c := by simp [holds]

theorem arc_active (a : Arc G) :
    active b x (.inl a) ↔ a ∈ events G x := by
  rw [mem_events]
  simp [active,uses,or_imp,forall_and]

theorem tuple_active (i : Fin (width m)) (j : Fin (slots m h)) :
    active b x (.inr (i,j)) ↔ ∀ k, b i j k ∈ events G x := by
  simp only [active,uses,mem_events]
  constructor
  · exact fun hh k => ⟨hh _ ⟨k,Or.inl rfl⟩,hh _ ⟨k,Or.inr rfl⟩⟩
  rintro hh _ ⟨k,rfl|rfl⟩
  · exact (hh k).1
  exact (hh k).2

theorem unique (hh : 0 < h) (hx : Legal G x) : Alone (holds b e x) (e none) := by
  intro w
  refine ⟨?_,Or.inl⟩
  rintro (he|⟨c,_,ha⟩)
  · exact he
  have hn (a : Arc G) (h : a ∈ events G x) : False :=
    hx (mem_arcs.mp a.property) (mem_events.mp h).1 (mem_events.mp h).2
  rcases c with a|⟨i,j⟩
  · exact (hn a ((arc_active a).mp ha)).elim
  exact (hn _ ((tuple_active i j).mp ha ⟨0,hh⟩)).elim

end

end Mettapedia.Combinatorics.WitnessRigidity.SelectiveBank
