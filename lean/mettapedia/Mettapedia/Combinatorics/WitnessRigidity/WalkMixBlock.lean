import Mettapedia.Combinatorics.WitnessRigidity.WalkMixNear

/-!
# Uniform control of arbitrary events of the vector of residues
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WalkMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {p : ℕ} [NeZero p]

variable {D : Type} [Fintype D]

abbrev Block (D : Type) (p : ℕ) := D → Bits (Fin (steps p))

def vector (x : Block D p) (j : D) : ZMod p := residue p (x j)

theorem block (hp : 1 < p) (hd : Fintype.card D ≤ p) :
    Near p (vector (D := D) (p := p)) := by
  constructor
  · intro y
    choose x hx using fun i => occurs hp (y i)
    exact ⟨x,funext hx⟩
  intro S hs
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx⟩ := hn
    let T (i : D) := bin (steps p) (vector x i)
    let e (z : S) (i : D) : ↥(T i) :=
      ⟨z.val i,mem_filter.mpr ⟨mem_univ _,congrFun (hs _ z.property x hx) i⟩⟩
    have hi : Function.Injective e := by
      intro a b hab
      exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun hab i))
    have hh := Fintype.card_le_of_injective e hi
    simp only [Fintype.card_pi,Fintype.card_coe] at hh
    simp only [Block,Bits,Fintype.card_fun,ZMod.card,Fintype.card_bool,Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ hh).trans (product hd (vector x))
  simp [not_nonempty_iff_eq_empty.mp hn]

omit [NeZero p] in
theorem Near.linear {A V W : Type} [Fintype A] [Fintype V] [Fintype W]
    [AddCommGroup V] [AddCommGroup W] {f : A → V} (h : Near p f)
    (g : V → W) (ha : ∀ a b, g (a+b) = g a + g b) (hg : Function.Surjective g) :
    Near p (g ∘ f) := by
  apply h.push g hg
  intro w
  simpa only [card_filter,LabelCover.tick] using LabelCover.uniform g ha hg w

end

end Mettapedia.Combinatorics.WitnessRigidity.WalkMix
