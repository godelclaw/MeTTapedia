import Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula

/-!
# From linear occurrences of parameters to separated bit addresses
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
open Finset CrossRead ProbeProjection ProbeProjection.Rows
open scoped Classical

noncomputable section

variable {C I Y R : Type*} {n : ℕ}

abbrev Scheme (Y I : Type*) := Form Y (Bool ⊕ I)

def dom (e : Tag Y ↪ Bits R) (n : ℕ) (z : Bits (Address n R)) :=
  ∃ a : Form Y Bool, a.size ≤ n ∧ a.code e n = z

def sat (e : Tag Y ↪ Bits R) (n : ℕ) (z : Bits (Address n R)) (y : Bits Y) :=
  ∃ a : Form Y Bool, a.size ≤ n ∧ a.code e n = z ∧ a.eval id y = true

theorem sat_code {a : Form Y Bool} (ha : a.size ≤ n) (e : Tag Y ↪ Bits R) (y : Bits Y) :
    sat e n (a.code e n) y ↔ a.eval id y = true := by
  constructor
  · rintro ⟨b,hb,he,h⟩
    rwa [← Form.inj hb he]
  · exact fun h => ⟨a,ha,rfl,h⟩

namespace Form

def uses (a : Scheme Y I) := (a.word (.inl false)).filterMap source

@[simp] theorem uses_atom (i : Y) : uses (I := I) (atom i) = [] := by
  simp [uses,word,source,tap]

@[simp] theorem uses_fixed (b : Bool) : uses (Y := Y) (I := I) (bit (.inl b)) = [] := by
  simp [uses,word,source,tap]

@[simp] theorem uses_input (i : I) : uses (Y := Y) (bit (.inr i)) = [i] := by
  simp [uses,word,source,tap]

@[simp] theorem uses_neg (a : Scheme Y I) : a.neg.uses = a.uses := by
  simp [uses,word,List.filterMap_cons,source,tap]

@[simp] theorem uses_meet (a b : Scheme Y I) :
    (a.meet b).uses = a.uses ++ b.uses := by
  simp [uses,word,List.filterMap_cons,source,tap]

@[simp] theorem uses_join (a b : Scheme Y I) :
    (a.join b).uses = a.uses ++ b.uses := by
  simp [uses,word,List.filterMap_cons,source,tap]

@[simp] theorem size_specialize (a : Scheme Y I) (x : Bits I) :
    (a.map (value x)).size = a.size := by
  induction a <;> simp [size,map, *]

/-- Every input bit occurs at most once as a constant payload in the code.
The number of occurrences of each assignment variable is unrestricted. -/
theorem wire [Fintype R] (e : Tag Y ↪ Bits R) {a : Scheme Y I}
    (ha : a.size ≤ n) (hu : a.uses.Nodup) :
    ∃ p : Wiring I (Address n R), p.Separate univ ∧
      ∀ x, dom e n (p.bit x) ∧ ∀ y, sat e n (p.bit x) y ↔ a.eval (value x) y = true := by
  refine ⟨_,separates e n hu,?_⟩
  intro x
  have he : (plan e n (a.word (.inl false))).bit x = (a.map (value x)).code e n := by
    rw [realize]
    unfold code
    change _ = pack e n ((a.map (value x)).word (value x (.inl false)))
    rw [word_map]
    rfl
  have hb : (a.map (value x)).size ≤ n := by simpa using ha
  rw [he]
  refine ⟨⟨_,hb,rfl⟩,fun y => ?_⟩
  rw [sat_code hb,eval_map]
  rfl

end Form

end

end Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
