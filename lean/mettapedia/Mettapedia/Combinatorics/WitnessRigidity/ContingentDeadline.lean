import Mettapedia.Combinatorics.WitnessRigidity.ContingentWord

/-!
# Exact horizon and advice for the hidden word example

At horizon k, failure is equivalent to coverage of all k-letter prefixes.
Missing just one whole word can force all n actions, while one bit of
advice suffices for immediate success even on the full population.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Word
open Finset
variable {A : Type*} [DecidableEq A] {n k d : ℕ}

def full (s : Set (State A)) (k d : ℕ) :=
  ∀ l : List A, l.length = k → ∃ z : List A, z.length = d ∧ some (l ++ z) ∈ s

theorem no_plan [Nonempty A] {s : Set (State A)} (h : full s k d) :
    ¬ (game A).system.wins s k := by
  induction k generalizing s with
  | zero =>
    obtain ⟨l,_,hl⟩ := h [] rfl
    rw [System.zero]
    rintro ⟨_,ok⟩
    have := ok _ hl
    simp [Process.system,game] at this
  | succ k ih =>
    rw [System.succ]
    rintro (done | ⟨a,_,ok⟩)
    · obtain ⟨l,_,hl⟩ := h (List.replicate (k+1) (Classical.arbitrary A)) (by simp)
      obtain ⟨w,hw⟩ := (System.zero ..).mp done
      have := hw _ hl
      simp [Process.system,game] at this
    apply ih _ (ok (some (k+d)))
    intro l len
    obtain ⟨z,lz,hz⟩ := h (a :: l) (by simp [len])
    refine ⟨z,lz,_,hz,?_⟩
    simp [Process.system,game,step,len,lz]

theorem play_prefix (l y : List A) (len : l.length ≤ y.length) :
    (game A).system.safe (play l) (some y) ↔ ¬ ∃ z : List A, y = l ++ z := by
  induction l generalizing y with
  | nil => rw [play,Process.finish]; simp [game]
  | cons a l ih =>
    cases y with
    | nil => simp at len
    | cons b y =>
      rw [play,Process.move]
      change (game A).system.safe (play l) (step (some (b :: y)) a) ↔ _
      by_cases e : b = a
      · subst b; simp [step,ih y (by simpa using len)]
      · simp [step,e,play_none]

theorem horizon [Nonempty A] {s : Set (State A)} (sub : s ⊆ population A (k+d)) :
    ¬ (game A).system.wins s k ↔ full s k d := by
  refine ⟨fun no l len => ?_,no_plan⟩
  by_contra miss
  apply no
  have win : (game A).system.wins s l.length := by
    refine ⟨play l,?_⟩
    intro x hx
    obtain ⟨y,rfl⟩ := sub hx
    apply (play_prefix l (List.ofFn y) (by simp [len])).mpr
    rintro ⟨z,e⟩
    have t := congrArg List.length e
    simp only [List.length_ofFn,List.length_append,len] at t
    exact miss ⟨z,by omega,e ▸ (show some (List.ofFn y) ∈ s from hx)⟩
  exact len ▸ win

omit [DecidableEq A] in
theorem mem_population (l : List A) (len : l.length = n) :
    some l ∈ population A n := by
  subst n
  exact ⟨l.get,by simp [initial]⟩

/-- Deleting any one world from the full population costs exactly the
original length. The remaining worlds still cover every shorter prefix. -/
theorem one_missing [Nontrivial A] (x : Fin n → A) (k : ℕ) :
    (game A).system.wins (population A n \ {initial x}) k ↔ n ≤ k := by
  constructor
  · intro win
    by_contra! short
    have all : full (population A n \ {initial x}) k (n-k) := by
      intro l len
      obtain ⟨a,b,ne⟩ := exists_pair_ne A
      let z := List.replicate (n-k-1) a
      have ha : (a :: z).length = n-k := by simp [z]; omega
      have hb : (b :: z).length = n-k := by simp [z]; omega
      by_cases eq : some (l ++ a :: z) = initial x
      · refine ⟨b :: z,hb,mem_population _ (by rw [List.length_append,hb,len]; omega),?_⟩
        change some (l ++ b :: z) ≠ initial x
        rw [← eq]
        simp [ne.symm]
      · exact ⟨a :: z,ha,mem_population _ (by rw [List.length_append,ha,len]; omega),eq⟩
    exact no_plan all win
  · exact fun le => System.extend _ _ le
      (wins_missing Set.sdiff_subset x (by simp))

/-- The irreducible obstruction may be exponentially large while two
messages suffice to escape it. -/
theorem two_labels [Nontrivial A] (n : ℕ) :
    (game A).system.uses (population A (n+1)) 1 2 := by
  obtain ⟨a,b,ne⟩ := exists_pair_ne A
  let e : State A → Fin 2 := fun s => if step s a = none then 0 else 1
  let p : Fin 2 → Plan A (Option ℕ) Unit 1 :=
    fun i => .move (if i = 0 then a else b) (fun _ => .finish ())
  refine ⟨e,p,?_⟩
  rintro _ ⟨x,rfl⟩
  by_cases eq : x 0 = a
  · simp [p,e,initial,List.ofFn_succ,Process.move,game,step,eq,ne]
  · simp [p,e,initial,List.ofFn_succ,Process.move,game,step,eq]

theorem no_single_label [Nonempty A] (n k : ℕ) :
    ¬ (game A).system.uses (population A n) k 1 := by
  rintro ⟨e,p,h⟩
  apply never (A := A) n k
  exact ⟨p 0,fun x hx => (Subsingleton.elim (e x) 0) ▸ h x hx⟩

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Word
