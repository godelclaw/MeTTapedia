import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderOptimalBins

/-!
# Bipartiteness of every collision graph characterizes realizable pair reports
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Pairing

variable {I H P K U V W X Y : Type*} {n a b : ℕ}

variable {c : H × P → H × P → ℝ} {bin : H → H → P → K}
  {i j u : H} {p q : P}

def Bipartite (bin : H → H → P → K) :=
  ∀ p q, p ≠ q → ∃ t : H → Prop,
    ∀ i j, i ≠ j → bin i j p = bin i j q → (t i ↔ ¬t j)

theorem Safe.bipartite (h : Safe c bin) (hc : Oriented c) : Bipartite bin :=
  fun p q hp => ⟨fun i => 0 < c (i,p) (i,q),fun _ _ hi he => h.opposite hc hi hp he⟩

def Switches (bin : H → H → P → K) (s : H → P → P → Prop) :=
  (∀ i p q, s i p q → s i q p) ∧ (∀ i j p q, i ≠ j → p ≠ q →
    bin i j p = bin i j q → (s i p q ↔ ¬ s j p q))

variable [LinearOrder P]

theorem Bipartite.switch (h : Bipartite bin) : ∃ s, Switches bin s := by
  have hh (p q : P) : ∃ t : H → Prop, ∀ i j, i ≠ j → p ≠ q →
      bin i j p = bin i j q → (t i ↔ ¬t j) := by
    rcases eq_or_ne p q with he|he
    · exact ⟨fun _ => False,fun _ _ _ hp => (hp he).elim⟩
    obtain ⟨t,ht⟩ := h p q he
    exact ⟨t,fun i j hi _ => ht i j hi⟩
  choose t ht using hh
  refine ⟨fun i p q => t (min p q) (max p q) i,?_,?_⟩
  · intro i p q
    dsimp only
    rw [min_comm p q,max_comm p q]
    exact id
  intro i j p q hi hp he
  dsimp only
  rcases le_total p q with hl|hl
  · rw [min_eq_left hl,max_eq_right hl]
    exact ht _ _ _ _ hi hp he
  rw [min_eq_right hl,max_eq_left hl]
  exact ht _ _ _ _ hi hp.symm he.symm

omit [LinearOrder P] in
theorem Switches.bipartite {s} (h : Switches bin s) : Bipartite bin :=
  fun p q hp => ⟨fun i => s i p q,fun i j hi => h.2 i j p q hi hp⟩

variable [Fintype P]
  {s : H → P → P → Prop}

def Switches.layout (d : Switches bin s) (χ : P × P → Bool) : Layout H P where
  good i p q := p = q ∨ (χ (min p q,max p q) = true ↔ s i p q)
  refl _ _ := .inl rfl
  sym := by
    intro i p q
    rintro (he|he)
    · exact .inl he.symm
    right
    rw [min_comm q p,max_comm q p,he]
    exact ⟨d.1 _ _ _,d.1 _ _ _⟩
  swap := s
  sym_swap := d.1
  key := Plane.index _

variable [Fintype H] {A : ℝ}

theorem Switches.safe (d : Switches bin s) (h : Identifies bin) (χ : P × P → Bool) (A : ℝ) :
    Safe ((d.layout χ).frame.price A 1) bin := by
  intro i j u v p q hi hu he
  obtain ⟨rfl,rfl⟩ := h i j u v p q hi hu he
  rcases eq_or_ne p q with rfl|hp
  · exact .inl ⟨rfl,rfl⟩
  have hs := d.2 _ _ _ _ hi hp he
  have hg : (d.layout χ).good i p q ↔ ¬ (d.layout χ).good j p q := by
    simp only [layout,hp,false_or,hs]
    tauto
  right
  rw [(d.layout χ).paired hp hg hs]
  norm_num

theorem realizable (ha : 2 ≤ A) :
    (∃ L : Layout H P, Safe (L.frame.price A 1) bin) ↔ Identifies bin ∧ Bipartite bin := by
  constructor
  · rintro ⟨L,h⟩
    exact ⟨crossing_rule L ha h,h.bipartite (skew_rule L ha)⟩
  rintro ⟨hi,hb⟩
  obtain ⟨s,hs⟩ := hb.switch
  exact ⟨_,hs.safe hi (fun _ => false) A⟩

end Pairing
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
