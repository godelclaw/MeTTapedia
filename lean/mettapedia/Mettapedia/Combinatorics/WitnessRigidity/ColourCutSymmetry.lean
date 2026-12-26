import Mettapedia.Combinatorics.WitnessRigidity.ColourCutFano
import Mettapedia.Combinatorics.WitnessRigidity.ColourCutMasks

/-!
# Certifying coverage of the balanced Heawood cuts

Five incidence maps and a point-line duality act on the masks. A
short product of powers suffices. The proof checks the edges and
the whole middle layer without using a group order or assuming
that the seed cuts lie in separate orbits.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ColourCut.Heawood
open DynamicCover Finset

abbrev Gen := Fin 6

def act : Gen → V → V :=
  ![![1,3,5,2,0,6,4,9,10,13,7,8,11,12],
    ![0,3,4,5,6,1,2,7,12,13,8,9,10,11],
    ![0,1,2,4,3,6,5,11,8,13,10,7,12,9],
    ![0,1,2,5,6,3,4,7,12,13,10,11,8,9],
    ![0,2,1,3,4,6,5,9,8,7,10,13,12,11],
    ![7,8,9,10,11,12,13,0,1,2,3,4,5,6]]

def arc (u v : V) := (u,v) ∈ edges ∨ (v,u) ∈ edges

theorem generators : ∀ g : Gen, ∀ u v : V, (act g u = act g v → u = v) ∧
    (arc (act g u) (act g v) ↔ arc u v) := by
  unfold arc
  decide +kernel

noncomputable def permutation (g : Gen) : V ≃ V :=
  Equiv.ofBijective (act g) (Finite.injective_iff_bijective.mp fun u v => (generators g u v).1)

theorem respects (g : Gen) (x : V → Colour) :
    Good (x ∘ permutation g) ↔ Good x := by
  have diff {z : V → Colour} (h : Good z) {i j : V} (a : arc i j) : z i ≠ z j := by
    rcases a with e | e
    · exact h _ _ e
    · exact (h _ _ e).symm
  constructor
  · intro h u v uv
    obtain ⟨i,rfl⟩ := (permutation g).surjective u
    obtain ⟨j,rfl⟩ := (permutation g).surjective v
    exact diff h ((generators g i j).2.mp (.inl uv))
  · intro h u v uv
    exact diff h ((generators g u v).2.mpr (.inl uv))

def turn (g : Gen) (m : ℕ) := bits (side m ∘ act g)

def turns (g : Gen) (m : ℕ) : ℕ → ℕ
  | 0 => m
  | i+1 => turn g (turns g m i)

theorem turns_eq (K : Type*) [Field K] (g : Gen) (m i : ℕ) :
    width K (side (turns g m i)) = width K (side m) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e : side (turns g m (i+1)) = side (turns g m i) ∘ permutation g :=
      funext (bits_at (side (turns g m i) ∘ act g))
    rw [e, ← ih]
    exact rename K (permutation g) (respects g) _

def orbit : List (Gen × ℕ) → ℕ → ℕ
  | [], m => 2^m ||| 2^(m ^^^ 16383)
  | (g,k)::l, m => unionBits (fun j => orbit l (turns g m j)) (List.range k)

theorem orbit_sound (K : Type*) [Field K] (l : List (Gen × ℕ)) (a m : ℕ)
    (h : (orbit l m).testBit a = true) : width K (side a) = width K (side m) := by
  induction l generalizing m with
  | nil =>
    simp only [orbit, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | rfl
    · rfl
    · have e : side (m ^^^ 16383) = (!side m ·) := by
        funext i
        have h14 : (16383 : ℕ).testBit i = true := by
          change (2^14-1 : ℕ).testBit i = true
          rw [Nat.testBit_two_pow_sub_one, decide_eq_true i.isLt]
        simp [side, Nat.testBit_xor, h14]
      rw [e, complement]
  | cons g l ih =>
    obtain ⟨g,k⟩ := g
    rw [orbit, unionBits_iff] at h
    obtain ⟨j,_,hj⟩ := h
    exact (ih _ hj).trans (turns_eq K g m j)

def stages : List (Gen × ℕ) := [(0,7),(1,3),(2,2),(3,2),(4,2),(5,2)]

def Balanced (s : V → Bool) := (univ.filter fun i => s i).card = 7

def layer := atLeast 14 7 ^^^ atLeast 14 8

theorem transfer (K : Type*) [Field K] {seeds : List ℕ}
    (complete : unionBits (orbit stages) seeds = layer) (s : V → Bool) (h : Balanced s) :
    ∃ m ∈ seeds, width K s = width K (side m) := by
  have yes := (atLeast_bits s 7 (by decide)).mpr (le_of_eq h.symm)
  have no : (atLeast 14 8).testBit (bits s) = false := by
    rw [Bool.eq_false_iff, ne_eq, atLeast_bits s 8 (by decide), show (univ.filter fun i => s i).card = 7 from h]
    decide
  have t : (unionBits (orbit stages) seeds).testBit (bits s) = true := by
    rw [complete, layer, Nat.testBit_xor, yes, no]
    rfl
  obtain ⟨m, hm, hit⟩ := (unionBits_iff ..).mp t
  have eq := orbit_sound K stages (bits s) m hit
  rw [show side (bits s) = s from funext (bits_at s)] at eq
  exact ⟨m, hm, eq⟩

end Mettapedia.Combinatorics.WitnessRigidity.ColourCut.Heawood
