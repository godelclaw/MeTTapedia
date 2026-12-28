import Mettapedia.Combinatorics.WitnessRigidity.ProbeDecision

/-!
# Addressing a list of symbols with one data bit per symbol
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection.Rows
open Finset CrossRead ProbeProjection
open scoped Classical

noncomputable section

variable {H R I : Type*}

abbrev Address (n : ℕ) (R : Type*) := Fin n × Option R
abbrev Row (H I : Type*) := H × (Bool ⊕ I)

def value (x : Bits I) : Bool ⊕ I → Bool := Sum.elim id x

def tap : Bool ⊕ I → Option I := Sum.elim (fun _ => none) some

def source (c : Row H I) := tap c.2

def plug (x : Bits I) (c : Row H I) : H × Bool := (c.1,value x c.2)

/-- A list can be shorter than its capacity. Every unused address reads zero. -/
def pack (e : H ↪ Bits R) (n : ℕ) (l : List (H × Bool)) : Bits (Address n R) :=
  fun p => match l[p.1.val]? with
  | none => false
  | some c => match p.2 with
    | none => c.2
    | some i => e c.1 i

def plan (e : H ↪ Bits R) (n : ℕ) (l : List (Row H I)) : Wiring I (Address n R) where
  tap p := match p.2 with
    | none => l[p.1.val]?.bind source
    | some _ => none
  mask := pack e n (l.map (plug fun _ => false))

theorem realize (e : H ↪ Bits R) (n : ℕ) (l : List (Row H I)) (x : Bits I) :
    (plan e n l).bit x = pack e n (l.map (plug x)) := by
  funext ⟨j,r⟩
  simp only [Wiring.bit,plan,pack,List.getElem?_map]
  cases he : l[j.val]? with
  | none => cases r <;> rfl
  | some c => rcases c with ⟨a,b|i⟩ <;> cases r <;> simp [source,tap,plug,value]

theorem source_mem {l : List (Row H I)} {j : ℕ} {i : I}
    (h : l[j]?.bind source = some i) : i ∈ l.filterMap source := by
  cases e : l[j]? with
  | none => simp [e] at h
  | some c =>
    exact List.mem_filterMap.mpr ⟨c,List.mem_of_getElem? e,by simpa [e] using h⟩

theorem position {l : List (Row H I)} (hn : (l.filterMap source).Nodup)
    {j k : ℕ} {i : I} (hj : l[j]?.bind source = some i)
    (hk : l[k]?.bind source = some i) : j = k := by
  induction l generalizing j k with
  | nil => simp at hj
  | cons c l ih =>
    cases he : source c with
    | none =>
      simp only [List.filterMap_cons,he] at hn
      cases j <;> cases k <;> simp [he] at hj hk ⊢
      exact ih hn hj hk
    | some u =>
      simp only [List.filterMap_cons,he,List.nodup_cons] at hn
      cases j <;> cases k <;> simp [he] at hj hk ⊢
      · exact (hn.1 (hj.symm ▸ source_mem hk)).elim
      · exact (hn.1 (hk.symm ▸ source_mem hj)).elim
      · exact ih hn.2 hj hk

theorem separates [Fintype R] (e : H ↪ Bits R) (n : ℕ) {l : List (Row H I)}
    (hn : (l.filterMap source).Nodup) : (plan e n l).Separate univ := by
  rintro ⟨j,r⟩ _ ⟨k,s⟩ _ i hj hk
  cases r <;> cases s <;> simp [plan] at hj hk ⊢
  exact Fin.ext (position hn hj hk)

theorem at_row {l : List (H × Bool)} {e : H ↪ Bits R} {n j : ℕ}
    (hj : j < n) {a : H × Bool} (ha : l[j]? = some a) :
    (fun r => pack e n l (⟨j,hj⟩,some r)) = e a.1 ∧
      pack e n l (⟨j,hj⟩,none) = a.2 := by
  simp [pack,ha]

theorem same_row {l l' : List (H × Bool)} {e : H ↪ Bits R} {n j : ℕ}
    (h : pack e n l = pack e n l') (hj : j < n) {a b : H × Bool}
    (ha : l[j]? = some a) (hb : l'[j]? = some b) : a = b := by
  obtain ⟨he,hf⟩ := at_row (e := e) hj ha
  obtain ⟨hg,hi⟩ := at_row (e := e) hj hb
  rw [h] at he hf
  exact Prod.ext (e.injective (he.symm.trans hg)) (hf.symm.trans hi)

def Agree {A : Type*} (l m : List A) :=
  ∀ (i : ℕ) {a b : A}, l[i]? = some a → m[i]? = some b → a = b

theorem agree_cons {A : Type*} {a b : A} {l m : List A} :
    Agree (a::l) (b::m) ↔ a = b ∧ Agree l m := by
  refine ⟨fun h => ⟨h 0 rfl rfl,fun j => h (j+1)⟩,?_⟩
  rintro ⟨rfl,h⟩ (_|i) a b ha hb
  · exact (Option.some.inj ha).symm.trans (Option.some.inj hb)
  · exact h i ha hb

theorem agree_of_pack {l m : List (H × Bool)} {e : H ↪ Bits R} {n : ℕ}
    (h : pack e n l = pack e n m) (hl : l.length ≤ n) : Agree l m := by
  intro i a b ha hb
  exact same_row h (lt_of_lt_of_le (List.getElem?_eq_some_iff.mp ha).choose hl) ha hb

end

end Mettapedia.Combinatorics.WitnessRigidity.ProbeProjection.Rows
