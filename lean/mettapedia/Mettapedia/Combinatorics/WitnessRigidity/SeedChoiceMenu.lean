import Mettapedia.Combinatorics.WitnessRigidity.SeedChoiceBudget

/-!
# The cost of narrowing a choice to a list containing a successful check
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
variable {I W O Z : Type*} {r : ℕ} {f : (I → Bool) → Bool}
variable {p : W → Strategy I (Option Bool)}
def Exact (f : (I → Bool) → Bool) (p : W → Strategy I (Option Bool)) :=
  ∀ x a b, answer (p a) x = some b → b = f x

def Budget (p : W → Strategy I (Option Bool)) (r : ℕ) :=
  ∀ x a, paid (p a) x ≤ r

def works (p : W → Strategy I (Option Bool)) (x : I → Bool) (a : W) :=
  (answer (p a) x).isSome = true

theorem limit_exact {a : W → Strategy I Bool} (h : ∀ x w, answer (a w) x = f x) (r : ℕ) :
    Exact f (fun w => limit r (a w)) := by
  intro x w b hh
  rw [(deadline ..).2,h x w] at hh
  split at hh <;> simp_all

theorem limit_budget (a : W → Strategy I Bool) (r : ℕ) :
    Budget (fun w => limit r (a w)) r := fun x w => (check a r x w).1

def scan (p : W → Strategy I (Option Bool)) : List W → Strategy I Bool
  | [] => .stop false
  | a :: l => (p a).bind (fun b => match b with
    | some v => .stop v
    | none => scan p l)

theorem scan_bound (hb : Budget p r) (l : List W) (x : I → Bool) :
    paid (scan p l) x ≤ l.length * r := by
  induction l with
  | nil => simp [paid,scan,run]
  | cons a l ih =>
    have hh := hb x a
    unfold paid at *
    rw [scan,cost_bind,List.length_cons,add_mul,one_mul]
    cases (run x (p a)).2 <;> simp [run] <;> omega

theorem scan_ok (he : Exact f p) (l : List W) (x : I → Bool)
    (h : ∃ a ∈ l, works p x a) : answer (scan p l) x = f x := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [answer,scan,run_bind]
    cases hh : (run x (p a)).2 with
    | some b => exact he x a b hh
    | none =>
      apply ih
      obtain ⟨b,hb,hb'⟩ := h
      rcases List.mem_cons.mp hb with rfl|hm
      · simp [works,answer,hh] at hb'
      exact ⟨b,hm,hb'⟩

theorem menu [Fintype I] [DecidableEq I] (hf : Full f) (he : Exact f p)
    (hb : Budget p r) (q : Strategy I (List W))
    (h : ∀ x, ∃ a ∈ answer q x, works p x a) :
    ∃ x, Fintype.card I ≤ paid q x + (answer q x).length * r := by
  obtain ⟨x,hx⟩ := length hf (q.bind (scan p)) id (fun x => by
    rw [run_bind]
    exact scan_ok he _ x (h x))
  rw [cost_bind] at hx
  exact ⟨x,hx.trans (Nat.add_le_add_left (scan_bound hb (answer q x) x) _)⟩

theorem chosen [Fintype I] [DecidableEq I] (hf : Full f) (he : Exact f p)
    (q : Strategy I W) (h : ∀ x, works p x (answer q x)) :
    ∃ x, ∀ i : I, i ∈ (run x q).1 ∨ i ∈ (run x (p (answer q x))).1 := by
  obtain ⟨x,hx⟩ := full hf (q.bind p) (fun b => b.getD false) (fun x => by
    rw [run_bind]
    change (answer (p (answer q x)) x).getD false = _
    have hh := h x
    unfold works at hh
    cases hv : answer (p (answer q x)) x with
    | none => simp [hv] at hh
    | some b => exact he _ _ _ hv)
  exact ⟨x,fun i => by simpa [run_bind,answer] using hx i⟩

theorem selection [Fintype I] [DecidableEq I] (hf : Full f) (he : Exact f p)
    (hb : Budget p r) (q : Strategy I W) (h : ∀ x, works p x (answer q x)) :
    ∃ x, Fintype.card I ≤ (run x q).1.toFinset.card + r := by
  obtain ⟨x,hx⟩ := chosen hf he q h
  let a := (run x q).1
  let b := (run x (p (answer q x))).1
  have hh : univ ⊆ a.toFinset ∪ b.toFinset := fun i _ => by
    simpa [a,b] using hx i
  rw [← card_univ]
  exact ⟨x,(card_le_card hh).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (b.toFinset_card_le.trans (hb x (answer q x))) _))⟩

end Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
