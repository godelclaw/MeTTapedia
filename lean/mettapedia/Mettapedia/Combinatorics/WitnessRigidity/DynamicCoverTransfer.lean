import Mettapedia.Combinatorics.WitnessRigidity.DynamicCoverFormula

/-!
# Changing cuts and sound recombination

A part may serve any collection of full assignments, provided one fixed
partial assignment can replace their selected coordinates. The cut may
vary freely between parts. A sound rectangle satisfies the condition,
as does a retained actual witness for all continuations it serves.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
open Finset Sum

variable {I S : Type*}

def Replaceable (F : (I → Bool) → Prop) (mask : I → Bool) (p : (I → Bool) → Prop) :=
  ∃ a, ∀ b, p b → F (splice mask a b)

def Recombines (F : (I → Bool) → Prop) (mask : I → Bool) (p : (I → Bool) → Prop) :=
  ∀ a b, p a → p b → F (splice mask a b)

theorem Recombines.replaceable {F p : (I → Bool) → Prop} {mask : I → Bool}
    (h : Recombines F mask p) : Replaceable F mask p := by
  by_cases e : ∃ a, p a
  · obtain ⟨a, ha⟩ := e
    exact ⟨a, fun b => h a b ha⟩
  exact ⟨fun _ => false, fun b hb => (e ⟨b, hb⟩).elim⟩

namespace Network
variable {R B : Type*} [Fintype R] [DecidableEq R] {G : Network R B} {m : ℕ}

theorem mass (connected : G.Connects m) {mask : Bits (R ⊕ B)}
    (bal : Balanced mask m) {p : Bits (R ⊕ B) → Prop}
    (ok : Replaceable (Models G.formula) mask p) :
    3^m * hits (fun x => p (encode (G.paint x))) ≤ Fintype.card (R → Colour) * 2^m := by
  classical
  obtain ⟨a, h⟩ := ok
  apply le_trans _ (part_bound connected bal a)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, (G.models_iff _).mp (h _ (mem_filter.mp hx).2)⟩

/-- This conclusion also measures the fraction of the sampled assignments
covered by an incomplete family. A part can be chosen after all bits
of the assignment have been seen. -/
theorem partial_cover (connected : G.Connects m)
    (parts : Finset S) (mask : S → Bits (R ⊕ B)) (p : S → Bits (R ⊕ B) → Prop)
    (q : (R → Colour) → Prop)
    (bal : ∀ s ∈ parts, Balanced (mask s) m)
    (ok : ∀ s ∈ parts, Replaceable (Models G.formula) (mask s) (p s))
    (cover : ∀ x, q x → ∃ s ∈ parts, p s (encode (G.paint x))) :
    3^m * hits q ≤ Fintype.card (R → Colour) * (parts.card * 2^m) :=
  partial_bound parts (fun s x => p s (encode (G.paint x))) q cover
    (fun s hs => mass connected (bal s hs) (ok s hs))

theorem dynamic (connected : G.Connects m)
    (parts : Finset S) (mask : S → Bits (R ⊕ B)) (p : S → Bits (R ⊕ B) → Prop)
    (bal : ∀ s ∈ parts, Balanced (mask s) m)
    (ok : ∀ s ∈ parts, Replaceable (Models G.formula) (mask s) (p s))
    (cover : ∀ b, Models G.formula b → ∃ s ∈ parts, p s b) :
    3^m ≤ parts.card * 2^m :=
  total_bound parts (fun s x => p s (encode (G.paint x)))
    (fun x => cover _ (G.paint_models x))
    (fun s hs => mass connected (bal s hs) (ok s hs))

theorem rectangles (connected : G.Connects m)
    (parts : Finset S) (mask : S → Bits (R ⊕ B)) (p : S → Bits (R ⊕ B) → Prop)
    (bal : ∀ s ∈ parts, Balanced (mask s) m)
    (sound : ∀ s ∈ parts, Recombines (Models G.formula) (mask s) (p s))
    (cover : ∀ b, Models G.formula b → ∃ s ∈ parts, p s b) :
    3^m ≤ parts.card * 2^m :=
  dynamic connected parts mask p bal (fun s hs => (sound s hs).replaceable) cover

/-- A family of actual witnesses at possibly different cuts. Each word
needs one applicable entry. No particular rule for choosing it is assumed. -/
theorem stored (connected : G.Connects m)
    (parts : Finset S) (mask a : S → Bits (R ⊕ B))
    (bal : ∀ s ∈ parts, Balanced (mask s) m)
    (cover : ∀ b, Models G.formula b →
      ∃ s ∈ parts, Models G.formula (splice (mask s) (a s) b)) :
    3^m ≤ parts.card * 2^m :=
  dynamic connected parts mask (fun s b => Models G.formula (splice (mask s) (a s) b))
    bal (fun s _ => ⟨a s, fun _ h => h⟩) cover

def vertexMask (cut : R ⊕ B → Bool) : Bits (R ⊕ B) := fun i => cut i.1

def replace (cut : R ⊕ B → Bool) (a x : R ⊕ B → Colour) : R ⊕ B → Colour :=
  fun i => if cut i then a i else x i

omit [Fintype R] [DecidableEq R] in
theorem encode_replace (cut : R ⊕ B → Bool) (a x : R ⊕ B → Colour) :
    encode (replace cut a x) = splice (vertexMask cut) (encode a) (encode x) := by
  funext ⟨v,i⟩
  cases h : cut v <;> simp [encode, replace, vertexMask, splice, h]

theorem stored_colours (connected : G.Connects m)
    (parts : Finset S) (cut : S → R ⊕ B → Bool) (a : S → R ⊕ B → Colour)
    (bal : ∀ s ∈ parts, Balanced (vertexMask (cut s)) m)
    (cover : ∀ x, Proper G.edge x →
      ∃ s ∈ parts, Proper G.edge (replace (cut s) (a s) x)) :
    3^m ≤ parts.card * 2^m := by
  apply stored connected parts (fun s => vertexMask (cut s)) (fun s => encode (a s)) bal
  intro b ok
  obtain ⟨x, hx, rfl⟩ := (G.models_iff _).mp ok
  obtain ⟨s, hs, h⟩ := cover x hx
  exact ⟨s, hs, (G.models_iff _).mpr ⟨_, h, (encode_replace _ _ _).symm⟩⟩

end Network
end Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
