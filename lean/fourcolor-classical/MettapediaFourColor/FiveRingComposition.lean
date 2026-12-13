import MettapediaFourColor.FiveRingExterior

/-!
# Three states are necessary, and separate pieces can always be joined

For a fixed length at least seven, a summary that makes all extension
decisions identifies at most those words with the same pairing. On
separate components a single permutation suffices to align the pairings.
-/
namespace FourColor.FiveRingReturn
open FiveCylinder FiveBandPalette

def sample (k : Key) : Word :=
  ![![0,1,0,1,2],![0,2,0,2,1],![0,3,0,3,1]] k

theorem samples : ∀ k, rim (sample k) ∧ Mark k (sample k) := by
  unfold Mark rim
  decide +kernel

/-- Only the reading at the first port is summarized. The other end
may still be tested with its entire word. -/
theorem three_needed {n : ℕ} (size : 7 ≤ n) {S : Type*} [Fintype S]
    (summary : Word → S)
    (exactness : ∀ a b, rim a → rim b → summary a = summary b →
      ∀ c, rim c → (Run n a c ↔ Run n b c)) :
    3 ≤ Fintype.card S := by
  have inj : Function.Injective (summary ∘ sample) := by
    intro i j eq
    obtain ⟨a,ma⟩ := samples i
    obtain ⟨b,mb⟩ := samples j
    have path := (exactness _ _ a b eq _ a).mp (transport size a a ma ma)
    exact (unique_key a).unique ma (path.keeps mb)
  simpa [Key] using Fintype.card_le_of_injective _ inj

theorem match_key {a : Word} (h : rim a) (k : Key) :
    ∃ s t : Colour, Mark k (Equiv.swap s t ∘ a) := by
  obtain ⟨i,repeatAt⟩ := echo h
  have choices : ∀ x y : Colour, x ≠ y → ∀ u : Key,
      ∃ s t : Colour, pair (Equiv.swap s t x) (Equiv.swap s t y) = u := by
    decide +kernel
  obtain ⟨s,t,tag⟩ := choices _ _ (h i) k
  exact ⟨s,t,i,congrArg (Equiv.swap s t) repeatAt,tag⟩

namespace Ports
variable {E : Type*} (p : Ports E) (G : SimpleGraph E)

/-- Supply the two boundary words from a colouring of the cut graph.
A single swap on the far side makes the annulus extendible. -/
theorem join_pieces {n : ℕ} (size : 6 ≤ n) (part : E → Bool)
    (cut : ∀ x y, G.Adj x y → part x = part y)
    (near : ∀ i, part (p.left i) = false) (far : ∀ i, part (p.right i) = true)
    (leftEdges : ∀ i, G.Adj (p.left i) (p.left (i + 1)))
    (rightEdges : ∀ i, G.Adj (p.right i) (p.right (i + 1)))
    (c : G.Coloring Colour) :
    ∃ (C : (p.graph G n).Coloring Colour) (s t : Colour),
      ∀ x, C (.inl x) = if part x then Equiv.swap s t (c x) else c x := by
  have hl : rim (c ∘ p.left) := fun i => c.valid (leftEdges i)
  have hr : rim (c ∘ p.right) := fun i => c.valid (rightEdges i)
  obtain ⟨k,ml,_⟩ := unique_key hl
  obtain ⟨s,t,mr⟩ := match_key hr k
  let e := Equiv.swap s t
  let d : G.Coloring Colour := .mk (fun x => if part x then e (c x) else c x) (by
    intro x y adj
    rw [cut _ _ adj]
    split
    · exact e.injective.ne (c.valid adj)
    · exact c.valid adj)
  have l : d ∘ p.left = c ∘ p.left := by
    funext i
    change (if part (p.left i) then _ else _) = _
    rw [near]; rfl
  have r : d ∘ p.right = e ∘ c ∘ p.right := by
    funext i
    change (if part (p.right i) then _ else _) = _
    rw [far]; rfl
  have ext : p.Extends G n d := by
    rw [interface _ _ _ size,l,r]
    exact ⟨hl,fun i => e.injective.ne (hr i),k,ml,mr⟩
  obtain ⟨C,agree⟩ := ext
  exact ⟨C,s,t,agree⟩

end Ports
end FourColor.FiveRingReturn
