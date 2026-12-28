import Mettapedia.Combinatorics.WitnessRigidity.TripleGrid

/-!
# A fixed pattern test with unique auxiliary values
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
open Finset CrossRead ProbeProjection
open scoped Classical

noncomputable section

variable {V I : Type*} {m : ℕ}

def flip (l : Lit V) : Lit V := (l.1,!l.2)

theorem flip_iff (y : Bits V) (l : Lit V) : holds y (flip l) ↔ ¬ holds y l := by
  simp [holds,flip,Bool.eq_not_iff]

def meet (o : V) (l r : Lit V) : Grid V (Fin 3) :=
  ![triple (o,false) l l, triple (o,false) r r, triple (o,true) (flip l) (flip r)]

theorem meet_iff (y : Bits V) (o : V) (l r : Lit V) :
    models (meet o l r) y ↔ (y o = true ↔ holds y l ∧ holds y r) := by
  simp only [models,meet,Fin.forall_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.forall_fin_zero,and_true,triple_iff,or_self_iff,flip_iff]
  have hu : holds y (o,false) ↔ y o ≠ true := by simp [holds]
  have hv : holds y (o,true) ↔ y o = true := Iff.rfl
  rw [hu,hv]
  tauto

abbrev Word (m : ℕ) := Bits (Fin m)
abbrev Feature (I : Type*) (m : ℕ) := I × Word m × Fin (m+1)
abbrev Var (V I : Type*) (m : ℕ) := Option (V ⊕ Feature I m)
abbrev Slots (I V : Type*) (m : ℕ) := I → Fin m → Option V

def input (v : Option V) : Var V I m := v.map Sum.inl

def test (i : I) (p : Word m) (l : Fin (m+1)) : Var V I m :=
  some (.inr (i,p,l))

def sample (y : Bits V) : Option V → Bool
  | none => true
  | some v => y v

def word (s : Slots I V m) (y : Bits V) (i : I) : Word m := fun a => sample y (s i a)

def MatchesTo (u p : Word m) (l : Fin (m+1)) :=
  ∀ a : Fin m, a.val < l.val → u a = p a

theorem prefix_zero (u p : Word m) : MatchesTo u p 0 := by simp [MatchesTo]

theorem prefix_all (u p : Word m) : MatchesTo u p (Fin.last m) ↔ u = p := by
  simp [MatchesTo,funext_iff]

theorem prefix_next (u p : Word m) (a : Fin m) :
    MatchesTo u p a.succ ↔ MatchesTo u p a.castSucc ∧ u a = p a := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by simp at hj ⊢; omega),h a (by simp)⟩
  · rintro ⟨h,he⟩ j hj
    by_cases hn : j = a
    · rwa [hn]
    · apply h
      have := Fin.val_ne_of_ne hn
      simp at hj ⊢
      omega

def encode (s : Slots I V m) (y : Bits V) : Bits (Var V I m)
  | none => true
  | some (.inl v) => y v
  | some (.inr (i,p,l)) => decide (MatchesTo (word s y i) p l)

def raw (z : Bits (Var V I m)) : Bits V := fun v => z (input (some v))

@[simp] theorem raw_encode (s : Slots I V m) (y : Bits V) :
    raw (encode s y) = y := rfl

theorem encode_injective (s : Slots I V m) : Function.Injective (encode s) :=
  Function.LeftInverse.injective (raw_encode s)

theorem test_iff (s : Slots I V m) (y : Bits V) (i : I) (p : Word m) (l : Fin (m+1)) :
    encode s y (test i p l) = true ↔ MatchesTo (word s y i) p l := by
  simp [encode,test]

theorem read_input (s : Slots I V m) {z : Bits (Var V I m)} (ht : z none = true)
    (i : I) (a : Fin m) : z (input (s i a)) = word s (raw z) i a := by
  unfold word
  cases s i a
  · exact ht
  · rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.TripleCNF
