import MettapediaFourColor.HexEarNames

/-!
# Connected partitions of a nine-site triangular cap
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p : W → Ink} {w : Word 6}

abbrev N := Fin 9

def edgeList : List (N × N) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),
   (6,0),(6,1),(6,5),(7,1),(7,2),(7,3),(8,3),(8,4),(8,5),
   (6,7),(6,8),(7,8)]

abbrev side (i j : N) := (i,j) ∈ edgeList ∨ (j,i) ∈ edgeList

def cap : SimpleGraph N where
  Adj := side
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨show ∀ x, ¬ side x x by decide +kernel⟩

def rim (i : Fin 6) : N := ⟨i.val,by omega⟩

theorem rim_edge (i) : cap.Adj (rim i) (rim (i+1)) :=
  (show ∀ i, side (rim i) (rim (i+1)) by decide +kernel) i

/-- Each digit is the chosen centre of its fibre. A leading zero is
implicit. The first map is the identity. -/
def maps : List ℕ :=
  [12345678,17371177,616343663,12341122,616345663,12145010,
   32343033,612365666,12343003,72347077,17375077,616365666]

def group (m : ℕ) (i : N) : N := Fin.ofNat 9 (m / 10^(8-i.val) % 10)

abbrev steps (f : N → N) := ∀ i, ∃ j, (i = j ∨ side i j) ∧ f i = f j ∧
  (j = f i ∨ side j (f i)) ∧ f (f i) = f i

abbrev clear (f : N → N) :=
  ∀ i : Fin 6, f (rim i) ≠ f (rim (i+1))

set_option maxHeartbeats 1200000 in
-- Check the two-step paths and the six retained edges in each request.
theorem connected_requests : ∀ m ∈ maps, steps (group m) ∧ clear (group m) := by
  decide +kernel

theorem pieces {f : N → N} (s : steps f) : Pieces cap f := by
  intro i t h x y u v
  have move {x y : N} (a : f x = i) (b : f y = i) (e : x = y ∨ side x y) :
      t x ↔ t y := by
    rcases e with rfl|e
    · exact Iff.rfl
    · exact ⟨h a b e,h b a (Or.symm e)⟩
  have leg (a : N) (ha : f a = i) : t a ↔ t (f a) := by
    obtain ⟨j,l,e,r,b⟩ := s a
    have eq := e.symm.trans ha
    exact (move ha eq l).trans (move eq (b.trans ha) r)
  intro k
  exact (leg y v).mpr ((show f x = f y from Eq.trans u (Eq.symm v)) ▸ (leg x u).mp k)

abbrev Cell (f : N → N) (i j : N) (u v : Ink) := u = v ↔ f i = f j

abbrev Tip (f : N → N) (w : Word 6) (a : Ink) :=
  Cell f 6 0 a (w 0) ∧ Cell f 6 1 a (w 1) ∧ Cell f 6 5 a (w 5)

abbrev Left (f : N → N) (w : Word 6) (a b : Ink) :=
  Cell f 6 7 a b ∧ Cell f 7 1 b (w 1) ∧ Cell f 7 2 b (w 2) ∧ Cell f 7 3 b (w 3)

abbrev Right (f : N → N) (w : Word 6) (a b c : Ink) :=
  Cell f 6 8 a c ∧ Cell f 7 8 b c ∧ Cell f 8 3 c (w 3) ∧
  Cell f 8 4 c (w 4) ∧ Cell f 8 5 c (w 5)

theorem check {u : N → Ink} {f : N → N} (h : OnPieces cap f u) :
    Tip f (u ∘ rim) (u 6) ∧ Left f (u ∘ rim) (u 6) (u 7) ∧
    Right f (u ∘ rim) (u 6) (u 7) (u 8) := by
  have on (i j) (e : side i j) : Cell f i j (u i) (u j) := h e
  exact ⟨⟨on 6 0 (by decide),on 6 1 (by decide),on 6 5 (by decide)⟩,
    ⟨on 6 7 (by decide),on 7 1 (by decide),on 7 2 (by decide),on 7 3 (by decide)⟩,
    on 6 8 (by decide),on 7 8 (by decide),on 8 3 (by decide),on 8 4 (by decide),on 8 5 (by decide)⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
