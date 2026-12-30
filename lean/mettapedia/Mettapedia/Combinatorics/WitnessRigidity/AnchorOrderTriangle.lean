import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderTogether

/-!
# Recovering a common point from the bins on a triangle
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

def Oriented (c : H × P → H × P → ℝ) :=
  ∀ i p q, p ≠ q → 0 < c (i,p) (i,q) → c (i,q) (i,p) ≤ 0

theorem Safe.moves (h : Safe c bin) (hi : i ≠ j) (hp : p ≠ q)
    (he : bin i j p = bin i j q) : 0 < c (i,p) (i,q) + c (j,p) (j,q) :=
  (h _ _ _ _ _ _ hi hi he).resolve_left (fun ha => hp (congrArg Prod.snd ha.1))

theorem Safe.opposite (h : Safe c bin) (hc : Oriented c) (hi : i ≠ j) (hp : p ≠ q)
    (he : bin i j p = bin i j q) : 0 < c (i,p) (i,q) ↔ ¬ 0 < c (j,p) (j,q) := by
  constructor
  · intro hs ht
    exact (h.moves hi hp.symm he.symm).not_ge
      (add_nonpos (hc _ _ _ hp hs) (hc _ _ _ hp ht))
  intro hn
  linarith [h.moves hi hp he]

theorem Safe.triangle (h : Safe c bin) (hc : Oriented c)
    (hi : i ≠ j) (hj : j ≠ u) (hu : u ≠ i) :
    Function.Injective (fun p => (bin i j p,bin j u p,bin u i p)) := by
  intro p q he
  by_contra hn
  obtain ⟨h1,h23⟩ := Prod.mk.inj he
  obtain ⟨h2,h3⟩ := Prod.mk.inj h23
  have hh := h.opposite hc hi hn h1
  rw [h.opposite hc hj hn h2,h.opposite hc hu hn h3] at hh
  tauto

variable [Fintype P]

def bins (bin : H → H → P → K) (i j : H) := univ.image (bin i j)

theorem Safe.three (h : Safe c bin) (hc : Oriented c)
    (hi : i ≠ j) (hj : j ≠ u) (hu : u ≠ i) :
    Fintype.card P ≤ (bins bin i j).card * ((bins bin j u).card * (bins bin u i).card) := by
  have hh := card_image_of_injective univ (h.triangle hc hi hj hu)
  rw [← card_univ,← hh,← card_product,← card_product]
  apply card_le_card
  exact image_subset_iff.mpr fun p hp => mem_product.mpr ⟨mem_image_of_mem _ hp,
    mem_product.mpr ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩⟩

end Pairing
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
