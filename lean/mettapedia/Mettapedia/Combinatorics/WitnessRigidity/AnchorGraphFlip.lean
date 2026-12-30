import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphParity

/-!
# Anchored isolation on a fixed marked subgraph
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead PortLine TripleCNF SkipLaw
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I A : Type*} {n : ℕ} {s : Slots I I n} {G : I → I → Prop}
variable {x : Bits I} {d y : I → Bits A}

def planes (I A : Type*) : (I → Bits A) ≃ (A → Bits I) :=
  ⟨fun z a i => z i a,fun z i a => z a i,fun _ => rfl,fun _ => rfl⟩

def At (s : Slots I I n) (x : Bits I) (d y : I → Bits A) :=
  feasible s d x y

theorem center (s : Slots I I n) (x : Bits I) (d : I → Bits A) : At s x d d :=
  ⟨fun _ _ => rfl,fun _ _ h => (h rfl).elim⟩

variable [Fintype I]

theorem same (hs : Listing s G) (i : I) (a : A) :
    scan s d i a ≠ scan s y i a ↔
      neighborBit G i (planes I A d a) ≠ neighborBit G i (planes I A y a) := by
  have he : xor (scan s d i a) (scan s y i a) =
      xor (neighborBit G i (planes I A d a)) (neighborBit G i (planes I A y a)) :=
    (scan_change hs i (planes I A d a) (planes I A y a)).trans
      ((graph_linear G) i _ _).symm
  generalize scan s d i a = b at *
  generalize scan s y i a = c at *
  generalize neighborBit G i (planes I A d a) = r at *
  generalize neighborBit G i (planes I A y a) = t at *
  cases b <;> cases c <;> cases r <;> cases t <;> simp_all

theorem planes_iff (hs : Listing s G) :
    At s x d y ↔ Power A (Touch (neighborBit G) x) (planes I A d) (planes I A y) := by
  constructor
  · intro h a i hi
    exact ⟨marked_of_change h.1 (Ne.symm hi),(same hs i a).mp (Ne.symm (h.2 i a (Ne.symm hi)))⟩
  intro h
  constructor
  · intro i hi
    funext a
    by_contra hn
    have := (h a i (Ne.symm hn)).1
    simp [hi] at this
  intro i a hi
  exact Ne.symm ((same hs i a).mpr (h a i (Ne.symm hi)).2)

theorem graph_maximum [Fintype A] (hs : Listing s G) (x : Bits I) :
    Maximum (At s x (A := A)) (largest (neighborBit G) x ^ Fintype.card A) := by
  have he : At s x (A := A) = fun d y =>
      Power A (Touch (neighborBit G) x) (planes I A d) (planes I A y) := by
    funext d y
    exact propext (planes_iff hs)
  rw [he]
  exact (((graph_linear G).maximum x).power A).pull _

theorem graph_lower [Fintype A] {K V : Type*} [Fintype K] {F : K → Finset V}
    {e : (I → Bits A) → V} (hs : Listing s G)
    (h : Anchors (At s x) e F) (he : Function.Injective e) :
    largest (neighborBit G) x ^ Fintype.card A ≤ Fintype.card K := by
  obtain ⟨_,hg⟩ := h.colors (center s x) he
  exact (graph_maximum hs x).lower hg

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
