import Mettapedia.Combinatorics.WitnessRigidity.ContingentVisible
import Mathlib.Data.Finset.Prod

/-!
# Sharpness without visible verification

The possible worlds forbid individual action scripts, including the final
answer. A single uninformative report suffices to attain the general bound.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Blind
open Finset
variable {A W : Type*} {n : ℕ}

abbrev Script (A W : Type*) := List A × W
abbrev State (A W : Type*) := Option (Script A W)

def cons (a : A) (s : Script A W) : Script A W := (a :: s.1,s.2)

private def insert : W ⊕ (A × Script A W) ↪ Script A W where
  toFun
    | .inl w => ([],w)
    | .inr (a,s) => cons a s
  inj' := by
    rintro (w | ⟨a,l,w⟩) (v | ⟨b,k,v⟩) <;> simp [cons]
    grind

def scripts (A W : Type*) [Fintype A] [Fintype W] : ℕ → Finset (Script A W)
  | 0 => univ.map ⟨fun w => ([],w),by intro _ _ e; exact congrArg Prod.snd e⟩
  | k+1 => (univ.disjSum (univ ×ˢ scripts A W k)).map insert

theorem mem_scripts [Fintype A] [Fintype W] (s : Script A W) :
    s ∈ scripts A W n ↔ s.1.length ≤ n := by
  induction n generalizing s with
  | zero =>
    obtain ⟨l,w⟩ := s
    cases l with
    | nil => exact iff_of_true (mem_map.mpr ⟨w,mem_univ _,rfl⟩) le_rfl
    | cons a l =>
      constructor
      · intro h
        obtain ⟨v,_,(e : (([],v) : Script A W) = (a :: l,w))⟩ := mem_map.mp h
        cases e
      · intro h; exact (Nat.not_succ_le_zero _ h).elim
  | succ n ih =>
    rw [scripts,mem_map]
    constructor
    · rintro ⟨z,hz,rfl⟩
      rcases z with w | ⟨a,s⟩
      · exact Nat.zero_le _
      · have : s ∈ scripts A W n := by simpa using hz
        exact Nat.succ_le_succ ((ih s).mp this)
    · obtain ⟨l,w⟩ := s
      intro len
      cases l with
      | nil => exact ⟨.inl w,by simp,rfl⟩
      | cons a l =>
        have : (l,w) ∈ scripts A W n := (ih _).mpr (Nat.le_of_succ_le_succ len)
        exact ⟨.inr (a,l,w),by simpa using this,rfl⟩

theorem count [Fintype A] [Fintype W] [Nonempty W] (n : ℕ) :
    (scripts A W n).card = cap (Fintype.card A) (Fintype.card W) n := by
  have pos := Fintype.card_pos (α := W)
  induction n with
  | zero => rw [scripts,card_map,card_univ,cap,max_eq_right pos]
  | succ n ih =>
    rw [scripts,card_map,card_disjSum,card_product,card_univ,card_univ,ih,cap]
    omega

/- At each step the single report conceals whether the chosen action
has already escaped the forbidden script. -/
variable [DecidableEq A]

def advance : State A W → A → State A W
  | some (b :: l,w), a => if b = a then some (l,w) else none
  | _, _ => none

theorem advance_eq (x : State A W) (a : A) (s : Script A W) :
    advance x a = some s ↔ x = some (cons a s) := by
  obtain ⟨l,w⟩ := s
  rcases x with _ | ⟨_ | ⟨b,k⟩,v⟩
  · simp [advance]
  · simp [advance,cons]
  · by_cases eq : b = a <;> simp [advance,cons,eq]

def game (A W : Type*) [DecidableEq A] : System (State A W) A Unit W where
  accept x w := x ≠ some ([],w)
  step x a _ y := y = advance x a

def path : {n : ℕ} → Plan A Unit W n → Script A W
  | _, .finish w => ([],w)
  | _, .move a next => cons a (path (next ()))

omit [DecidableEq A] in
theorem path_length (p : Plan A Unit W n) : (path p).1.length ≤ n := by
  induction p with
  | finish => exact Nat.zero_le _
  | move a next ih => exact Nat.succ_le_succ (ih ())

omit [DecidableEq A] in
theorem plan_of_length (s : Script A W) (len : s.1.length ≤ n) :
    ∃ p : Plan A Unit W n, path p = s := by
  induction n generalizing s with
  | zero =>
    obtain ⟨l,w⟩ := s
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero len)
    exact ⟨.finish w,rfl⟩
  | succ n ih =>
    obtain ⟨l,w⟩ := s
    cases l with
    | nil => exact ⟨.finish w,rfl⟩
    | cons a l =>
      obtain ⟨p,hp⟩ := ih (l,w) (Nat.le_of_succ_le_succ len)
      exact ⟨.move a (fun _ => p),by rw [path,hp]; rfl⟩

theorem fails_exactly (p : Plan A Unit W n) (x : State A W) :
    (game A W).safe p x ↔ x ≠ some (path p) := by
  induction p generalizing x with
  | finish => rw [System.safe,path]; rfl
  | move a next ih =>
    rw [System.safe,path,Ne,← advance_eq]
    constructor
    · exact fun h => (ih () _).mp (h.2 () _ rfl)
    · intro ne
      refine ⟨⟨(),_,rfl⟩,?_⟩
      rintro ⟨⟩ y (hy : y = advance x a)
      subst y
      exact (ih () _).mpr ne

theorem characterization (s : Set (State A W)) (n : ℕ) :
    ¬ (game A W).wins s n ↔ ∀ z : Script A W, z.1.length ≤ n → some z ∈ s := by
  constructor
  · intro no z len
    obtain ⟨p,rfl⟩ := plan_of_length z len
    by_contra miss
    exact no ⟨p,fun x hx => (fails_exactly p x).mpr (fun e => miss (e ▸ hx))⟩
  · rintro full ⟨p,hp⟩
    exact (fails_exactly p _).mp (hp _ (full _ (path_length p))) rfl

theorem sharp [Fintype A] [Fintype W] [Nonempty W] (n : ℕ) :
    ∃ s : Finset (State A W), s.card = cap (Fintype.card A) (Fintype.card W) n ∧
      ∀ t : Set (State A W), ¬ (game A W).wins t n ↔ (↑s : Set _) ⊆ t := by
  refine ⟨(scripts A W n).map ⟨some,fun _ _ => Option.some.inj⟩,by rw [card_map,count],fun t => ?_⟩
  rw [characterization]
  constructor
  · intro h x hx
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
    exact h z ((mem_scripts z).mp hz)
  · exact fun sub z len => sub (mem_map.mpr ⟨z,(mem_scripts z).mpr len,rfl⟩)

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Blind
