import Mettapedia.Combinatorics.WitnessRigidity.PrefixGuards

/-!
# Equal symbol counts for fixed witness predicates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
open Finset CrossRead ProbeProjection ProbeProjection.Rows LabelCover
open scoped Classical

noncomputable section

open Form

variable {Y I R : Type*}

theorem filler (k : ℕ) (b : Bool) :
    ∃ a : Form Y Bool, a.size = k+1 ∧ ∀ y, a.eval id y = b := by
  induction k generalizing b with
  | zero => exact ⟨bit b,rfl,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨a,ha,he⟩ := ih (!b)
    exact ⟨neg a,by simp [size,ha],by simp [eval,he]⟩

theorem Test.exact_length {P : Bits Y → Prop} {n : ℕ} (h : Test n P) :
    ∃ a : Form Y Bool, a.size = n+2 ∧ ∀ y, a.eval id y = true ↔ P y := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,hb'⟩ := filler (Y := Y) (n-a.size) true
  exact ⟨meet a b,by rw [size,hb]; omega,by simp [eval,hb',he]⟩

def layout (a : Scheme Y I) := (a.word (.inl false)).map source

theorem fixed_layout (a : Form Y Bool) :
    layout (fixed (I := I) a) = List.replicate a.size none := by
  have he : (fixed (I := I) a).word (.inl false) =
      (a.word false).map (fun c => (c.1,Sum.inl c.2)) := word_map _ _ _
  rw [layout,he,List.map_map]
  change (a.word false).map (fun _ => (none : Option I)) = _
  simp

theorem guards_layout {T T' : I → Form Y Bool}
    (ht : ∀ i, (T i).size = (T' i).size) (l : List I) :
    layout (guards T l) = layout (guards T' l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    unfold layout at *
    have h := fixed_layout (I := I) (T i)
    have h' := fixed_layout (I := I) (T' i)
    unfold layout at h h'
    simp only [guards,word,List.map_cons,List.map_append,ih,h,h',ht]

def compose (T : I → Form Y Bool) (a b : Form Y Bool) (l : List I) :=
  join (fixed a) (meet (fixed b) (guards T l))

theorem compose_layout {T T' : I → Form Y Bool} {a b a' b' : Form Y Bool}
    (ha : a.size = a'.size) (hb : b.size = b'.size)
    (ht : ∀ i, (T i).size = (T' i).size) (l : List I) :
    layout (compose T a b l) = layout (compose T' a' b' l) := by
  have he := guards_layout ht l
  have hf (u : Form Y Bool) := fixed_layout (I := I) u
  unfold layout at *
  simp only [compose,word,List.map_cons,List.map_append,hf,ha,hb,he]

theorem common_addresses {a b : Scheme Y I} (h : layout a = layout b)
    (e : Tag Y ↪ Bits R) (n : ℕ) :
    (plan e n (a.word (.inl false))).tap = (plan e n (b.word (.inl false))).tap := by
  funext ⟨j,r⟩
  cases r with
  | some => rfl
  | none =>
    have he := congrArg (fun l => l[j.val]?) h
    simp only [layout,List.getElem?_map] at he
    change (a.word (.inl false))[j.val]?.bind source = (b.word (.inl false))[j.val]?.bind source
    have hj (o : Option (Row (Tag Y) I)) : (o.map source).join = o.bind source := by
      cases o <;> rfl
    simpa only [hj] using congrArg Option.join he

end

end Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
