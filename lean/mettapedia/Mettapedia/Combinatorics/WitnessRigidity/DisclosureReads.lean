import Mettapedia.Combinatorics.WitnessRigidity.DisclosureBoxes

/-!
# Paying to observe again

A query is one coordinate read. A strategy may branch on every reply.
Its budget counts actual occurrences, including repeated reads.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Disclosure
open Finset
variable {I W Z : Type*}

inductive Strategy (I W : Type*) where
  | stop (w : W)
  | ask (i : I) (next : Bool → Strategy I W)

namespace Strategy

def run (f : I → Bool) : Strategy I W → List I × W
  | .stop w => ([],w)
  | .ask i next => let r := run f (next (f i)); (i :: r.1,r.2)

def bind (k : W → Strategy I Z) : Strategy I W → Strategy I Z
  | .stop w => k w
  | .ask i next => .ask i (fun b => bind k (next b))

theorem run_bind (p : Strategy I W) (k : W → Strategy I Z) (f : I → Bool) :
    run f (bind k p) =
      let a := run f p
      let b := run f (k a.2)
      (a.1 ++ b.1,b.2) := by
  induction p with
  | stop => rfl
  | ask i next ih => simp [bind,run,ih]

theorem cost_bind (p : Strategy I W) (k : W → Strategy I Z) (f : I → Bool) :
    (run f (bind k p)).1.length =
      (run f p).1.length + (run f (k (run f p).2)).1.length := by
  simp [run_bind]

theorem agree (p : Strategy I W) (f g : I → Bool)
    (h : ∀ i ∈ (run f p).1, f i = g i) : run f p = run g p := by
  induction p with
  | stop => rfl
  | ask i next ih =>
    simp only [run] at h ⊢
    rw [← h i (by simp),ih (f i) (fun j hj => h j (by simp [hj]))]

/-- Every input that agrees with this history must admit the actual answer. -/
theorem forces (p : Strategy I W) (R : (I → Bool) → W → Prop)
    (ok : ∀ f, R f (run f p).2) (f : I → Bool) :
    (run f p).2 ∈ shared R {g | ∀ i ∈ (run f p).1, f i = g i} := by
  intro g h
  exact (agree p f g h).symm ▸ ok g

/-- Two strategies with identical answers may have arbitrarily different costs. -/
def delay (i : I) (p : Strategy I W) : ℕ → Strategy I W
  | 0 => p
  | n+1 => .ask i (fun _ => delay i p n)

theorem run_delay (i : I) (p : Strategy I W) (n : ℕ) (f : I → Bool) :
    run f (delay i p n) = (List.replicate n i ++ (run f p).1,(run f p).2) := by
  induction n with
  | zero => simp [delay]
  | succ n ih => simp [delay,run,ih,List.replicate_succ]

end Strategy

open Strategy
variable [DecidableEq I] [Fintype I]

def bits (x : Finset I) (i : I) := decide (i ∈ x)

/-- A valid witness on every promised input, with no free initial summary. -/
def Solves (t : Finset (Finset I)) (n : ℕ) (p : Strategy I (Finset I)) :=
  ∀ x, feasible upper t x →
    let a := run (bits x) p
    a.1.length ≤ n ∧ a.2 ∈ t ∧ x ⊆ a.2

omit [DecidableEq I] [Fintype I] in
def scan (a b : Finset I) : List I → Strategy I (Finset I)
  | [] => .stop b
  | i :: l => .ask i (fun yes => if yes then .stop a else scan a b l)

omit [Fintype I] in
private theorem scan_spec (a b x : Finset I) (l : List I) :
    let z := run (bits x) (scan a b l)
    z.1.length ≤ l.length ∧
      ((z.2 = a ∧ ∃ i ∈ l, i ∈ x) ∨ (z.2 = b ∧ ∀ i ∈ l, i ∉ x)) := by
  induction l with
  | nil => simp [scan,run]
  | cons i l ih =>
    by_cases h : i ∈ x
    · simp [scan,run,bits,h]
    · simp only [scan,run,show bits x i = false by simp [bits,h],Bool.false_eq_true,
        ↓reduceIte,List.length_cons,Nat.succ_le_succ_iff]
      exact ⟨ih.1, ih.2.imp
        (fun ⟨e,j,hj,hx⟩ => ⟨e,j,List.mem_cons_of_mem _ hj,hx⟩)
        (fun ⟨e,hl⟩ => ⟨e,fun j hj => (List.mem_cons.mp hj).elim
          (fun eq => eq.symm ▸ h) (hl j)⟩)⟩

private theorem scan_solves (a b : Finset I) :
    Solves {a,b} (a \ b).card (scan a b (a \ b).toList) := by
  rintro x ⟨w,hw,hx⟩
  have le : x ⊆ a ∨ x ⊆ b := by
    simp only [mem_insert,mem_singleton] at hw
    exact hw.elim (fun h => .inl (h ▸ mem_upper.mp hx)) (fun h => .inr (h ▸ mem_upper.mp hx))
  obtain ⟨bound,h⟩ := scan_spec a b x (a \ b).toList
  refine ⟨by simpa using bound,?_⟩
  rcases h with ⟨e,i,hi,hit⟩ | ⟨e,none⟩
  · rw [e]
    exact ⟨by simp,le.resolve_right (fun sub =>
      (mem_sdiff.mp (mem_toList.mp hi)).2 (sub hit))⟩
  · rw [e]
    refine ⟨by simp,fun i hi => ?_⟩
    by_contra miss
    exact none i (mem_toList.mpr (mem_sdiff.mpr
      ⟨(le.resolve_right (fun sub => miss (sub hi))) hi,miss⟩)) hi

/-- Along the all-zero run, every possible singleton outside the returned
answer must be inspected. This bound works for arbitrary families of answers. -/
theorem missed_reads {t : Finset (Finset I)} {n : ℕ} {p : Strategy I (Finset I)}
    (ok : Solves t n p) {a : Finset I} (ha : a ∈ t) :
    (a \ (run (bits ∅) p).2).card ≤ n := by
  have sub : a \ (run (bits ∅) p).2 ⊆ (run (bits ∅) p).1.toFinset := by
    intro i hi
    obtain ⟨ia,miss⟩ := mem_sdiff.mp hi
    by_contra no
    have e : run (bits ∅) p = run (bits {i}) p := by
      apply agree
      intro j hj
      have ne : j ≠ i := fun h => no (List.mem_toFinset.mpr (h ▸ hj))
      simp [bits,ne]
    have h := (ok {i} ⟨a,ha,mem_upper.mpr (singleton_subset_iff.mpr ia)⟩).2.2
    rw [← e] at h
    exact miss (h (mem_singleton_self i))
  exact (card_le_card sub).trans ((List.toFinset_card_le _).trans
    (ok ∅ ⟨a,ha,mem_upper.mpr (empty_subset _)⟩).1)

/-- Exact adaptive cost for two possible answers. -/
theorem pair_reads (a b : Finset I) (n : ℕ) :
    (∃ p, Solves {a,b} n p) ↔ min (a \ b).card (b \ a).card ≤ n := by
  constructor
  · rintro ⟨p,h⟩
    have e := (h ∅ ⟨a,by simp,mem_upper.mpr (empty_subset _)⟩).2.1
    simp only [mem_insert,mem_singleton] at e
    rcases e with e | e
    · have h' := missed_reads h (a := b) (by simp)
      rw [e] at h'
      exact min_le_of_right_le h'
    · have h' := missed_reads h (a := a) (by simp)
      rw [e] at h'
      exact min_le_of_left_le h'
  · intro hn
    have lift {m} {p : Strategy I (Finset I)} (h : Solves {a,b} m p) (le : m ≤ n) :
        ∃ q, Solves {a,b} n q :=
      ⟨p,fun x hx => ⟨(h x hx).1.trans le,(h x hx).2⟩⟩
    rcases min_le_iff.mp hn with h | h
    · exact lift (scan_solves a b) h
    · exact lift (by rw [pair_comm]; exact scan_solves b a) h

/-- Uniform worst-case budget, allowing a different decision tree for each
disclosed pair of boxes. This counts queries alone. -/
theorem two_box_reads (n : ℕ) :
    (∀ t : Finset (Finset I), Boxes 2 t → ∃ p, Solves t n p) ↔
      Fintype.card I / 2 ≤ n := by
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := exists_subset_card_eq
      (s := (univ : Finset I)) (n := Fintype.card I / 2) (by simp; omega)
    have b := (pair_reads a aᶜ n).mp (h _ (small_boxes card_le_two))
    have ea : a \ aᶜ = a := by ext; simp
    have eb : aᶜ \ a = aᶜ := by ext; simp
    rw [ea,eb,card_compl,ha] at b
    omega
  intro hn t ht
  obtain ⟨s,sub,b,ok⟩ := boxes_menu t ht
  have lift {p} (h : Solves s n p) : ∃ q, Solves t n q :=
    ⟨p,fun x hx => let hx' := h x (ok x hx)
                   ⟨hx'.1,sub hx'.2.1,hx'.2.2⟩⟩
  by_cases two : s.card = 2
  · obtain ⟨a,b,_,e⟩ := card_eq_two.mp two
    have bound : min (a \ b).card (b \ a).card ≤ n := by
      have dis : Disjoint (a \ b) (b \ a) := by
        exact disjoint_left.mpr fun _ u v => (mem_sdiff.mp u).2 (mem_sdiff.mp v).1
      have hu := card_le_univ ((a \ b) ∪ (b \ a))
      rw [card_union_of_disjoint dis] at hu
      omega
    obtain ⟨p,hp⟩ := (pair_reads a b n).mpr bound
    exact lift (p := p) (e.symm ▸ hp)
  by_cases one : s.card = 1
  · obtain ⟨a,e⟩ := card_eq_one.mp one
    apply lift (p := .stop a)
    rw [e]
    rintro x ⟨w,hw,hx⟩
    obtain rfl := mem_singleton.mp hw
    exact ⟨Nat.zero_le _,mem_singleton_self _,mem_upper.mp hx⟩
  apply lift (p := .stop ∅)
  rintro x ⟨w,hw,_⟩
  have := card_pos.mpr (show s.Nonempty from ⟨w,hw⟩)
  omega

end Mettapedia.Combinatorics.WitnessRigidity.Disclosure
