import Mettapedia.Combinatorics.WitnessRigidity.ProfileCounting
import Mettapedia.Combinatorics.WitnessRigidity.ProfileImplication
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Counting propagating paths in a graph with one excluded colour per vertex

Along a path with prescribed incoming colour, each visited vertex has
at most two possible outgoing colours. Each fixes the excluded colour
uniquely. The same count holds in the presence of arbitrary conditions
off the path.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Profile
open Finset DynamicCover
open scoped Classical

variable {V I : Type*}

def Run (x : V → Colour) (c : Colour) : List V → Prop
  | [] => True
  | v :: tail => ∃ d, d ≠ c ∧ x v = -c-d ∧ Run x d tail

def Propagates (l : List V) (x : V → Colour) : Prop := ∃ c, Run x c l

theorem shade_step (z : Colour) (b : Bool) :
    shade z b ≠ shade z (!b) ∧ z = -shade z (!b) - shade z b := by decide +revert

theorem chain_run {E : V → V → Prop} {x : V → Colour}
    {a : Literal V} {l : List (Literal V)} (h : (a :: l).IsChain (Force E x)) :
    Run x (shade (x a.1) (!a.2)) ((a :: l).map Prod.fst) := by
  induction l generalizing a with
  | nil => exact ⟨_, (shade_step _ _).1, (shade_step _ _).2, trivial⟩
  | cons b l ih =>
    obtain ⟨ab, rest⟩ := List.isChain_cons_cons.mp h
    refine ⟨_, (shade_step _ _).1, (shade_step _ _).2, ?_⟩
    rw [ab.2]
    exact ih rest

theorem run_take {x : V → Colour} {c : Colour} {l : List V} (h : Run x c l)
    (n : ℕ) : Run x c (l.take n) := by
  induction l generalizing c n with
  | nil => simp [Run]
  | cons v l ih =>
    cases n with
    | zero => trivial
    | succ n =>
      obtain ⟨d, hc, hv, t⟩ := h
      exact ⟨d, hc, hv, ih t n⟩

theorem run_congr {x y : V → Colour} {c : Colour} {l : List V}
    (eq : ∀ v ∈ l, x v = y v) (h : Run x c l) : Run y c l := by
  induction l generalizing c with
  | nil => trivial
  | cons v l ih =>
    obtain ⟨d, hc, hv, t⟩ := h
    exact ⟨d, hc, (eq v (by simp)).symm.trans hv, ih (fun w hw => eq w (by simp [hw])) t⟩

noncomputable def shift (v : V) (a : Colour) : (V → Colour) ≃ (V → Colour) where
  toFun x w := if w = v then x w + a else x w
  invFun x w := if w = v then x w - a else x w
  left_inv x := funext (fun w => by by_cases h : w = v <;> simp [h])
  right_inv x := funext (fun w => by by_cases h : w = v <;> simp [h])

variable [Fintype V] [DecidableEq V]

theorem hits_subsingleton {A : Type*} [Fintype A] (p : A → Prop)
    (h : ∀ a b, p a → p b → a = b) : hits p ≤ 1 :=
  card_le_one.mpr fun a ha b hb => h a b (mem_filter.mp ha).2 (mem_filter.mp hb).2

theorem hits_empty {A : Type*} [Fintype A] (p : A → Prop)
    (h : ∀ a, ¬p a) : hits p = 0 := by simp [hits, h]

theorem one_coordinate (p : (V → Colour) → Prop) (v : V) (c : Colour)
    (off : ∀ x y, (∀ w, w ≠ v → x w = y w) → p x → p y) :
    3 * hits (fun x => x v = c ∧ p x) ≤ hits p := by
  have eq := double_count (fun x => x v = c ∧ p x) (shift v)
  rw [Fintype.card_fin] at eq
  rw [eq, hits_sum p]
  apply sum_le_sum
  intro x _
  by_cases hp : p x
  · rw [ite_eq_left hp]
    apply hits_subsingleton
    intro a b ha hb
    exact add_left_cancel (a := x v) (by simpa [shift] using ha.1.trans hb.1.symm)
  · rw [ite_eq_right hp, Nat.le_zero]
    apply hits_empty
    intro a h
    exact hp (off _ _ (fun w hw => by simp [shift, hw]) h.2)

theorem run_bound (p : (V → Colour) → Prop) {l : List V} (nd : l.Nodup)
    (off : ∀ x y, (∀ w, w ∉ l → x w = y w) → p x → p y) (c : Colour) :
    3^l.length * hits (fun x => Run x c l ∧ p x) ≤ 2^l.length * hits p := by
  induction l generalizing c with
  | nil => simp [Run]
  | cons v l ih =>
    obtain ⟨hn, nd⟩ := List.nodup_cons.mp nd
    let terms := fun (d : Colour) (x : V → Colour) => x v = -c-d ∧ Run x d l ∧ p x
    have piece (d : Colour) (_ : d ∈ univ.erase c) :
        3^(v :: l).length * hits (terms d) ≤ 2^l.length * hits p := by
      have disj : ∀ x y : V → Colour, (∀ w, w ≠ v → x w = y w) →
          Run x d l ∧ p x → Run y d l ∧ p y := by
        rintro x y e ⟨hr, hp⟩
        exact ⟨run_congr (fun w hw => e w (by rintro rfl; contradiction)) hr,
          off _ _ (fun w hw => e w (by rintro rfl; simp at hw)) hp⟩
      rw [List.length_cons, pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _
        (one_coordinate _ v (-c-d) disj)).trans (ih nd
          (fun x y e => off x y (fun w hw => e w (fun h => hw (List.mem_cons_of_mem _ h)))) d)
    have cover (x : V → Colour) (h : Run x c (v :: l) ∧ p x) :
        ∃ d ∈ univ.erase c, terms d x := by
      obtain ⟨⟨d, ne, e, r⟩, hp⟩ := h
      exact ⟨d, mem_erase.mpr ⟨ne, mem_univ _⟩, e, r, hp⟩
    apply (Nat.mul_le_mul_left _ (union_bound _ _ _ cover)).trans
    rw [Finset.mul_sum]
    apply (sum_le_sum piece).trans_eq
    simp [card_erase_of_mem, pow_succ', mul_assoc]

theorem path_bound (p : (V → Colour) → Prop) {l : List V} (nd : l.Nodup)
    (off : ∀ x y, (∀ w, w ∉ l → x w = y w) → p x → p y) :
    3^l.length * hits (fun x => Propagates l x ∧ p x) ≤ 3 * 2^l.length * hits p := by
  have cover (x : V → Colour) (h : Propagates l x ∧ p x) :
      ∃ c ∈ (univ : Finset Colour), Run x c l ∧ p x := by
    obtain ⟨⟨c, r⟩, hp⟩ := h
    exact ⟨c, mem_univ _, r, hp⟩
  apply (Nat.mul_le_mul_left _ (union_bound _ _ _ cover)).trans
  rw [Finset.mul_sum]
  simpa [mul_assoc] using sum_le_sum (s := (univ : Finset Colour))
    (fun c _ => run_bound p nd off c)

noncomputable def paths (walk : I → List V) : Tests V (V → Colour) I where
  vars i := (walk i).toFinset
  bad i := Propagates (walk i)

theorem path_count [Fintype I] (walk : I → List V) {m d : ℕ} {r : ℝ} (hr : 0 < r)
    (test : (d : ℝ) * (3 * (2/3 : ℝ)^(m+1)) ≤ (1-r) * r^m)
    (len : ∀ i, (walk i).length = m+1) (nd : ∀ i, (walk i).Nodup)
    (degree : ∀ v, (univ.filter fun i => v ∈ walk i).card ≤ d) :
    (3*r)^Fintype.card V ≤ (hits ((paths walk).Avoid univ) : ℝ) := by
  have c := (paths walk).count hr (by positivity) test
    (fun i => (List.toFinset_card_of_nodup (nd i)).trans (len i))
    (by simpa [paths] using degree)
  suffices (r ^ Fintype.card V * Fintype.card (V → Colour) ≤ (paths walk).mass univ) by
    simpa [mul_pow, Fintype.card_fun, mul_comm, Tests.mass] using this
  apply c
  intro i s
  suffices ∀ t : Finset V, (∀ w ∈ t, w ∉ walk i) →
      (hits (fun x => Propagates (walk i) x ∧ (paths walk).Avoid t x) : ℝ) ≤
      3 * (2/3 : ℝ)^(m+1) * (paths walk).mass t by
    apply this
    intro w h hw
    have mem : w ∈ (paths walk).vars i := List.mem_toFinset.mpr hw
    let _ : DecidableEq V := fun a b => Classical.propDecidable (a = b)
    exact (mem_sdiff.mp h).2 mem
  intro t disj
  let p := (paths walk).Avoid t
  have off : ∀ x y : V → Colour, (∀ w, w ∉ walk i → x w = y w) → p x → p y := by
    rintro x y e hx j sub ⟨a, run⟩
    apply hx j sub
    refine ⟨a, run_congr (fun w hw => (e w ?_).symm) run⟩
    exact disj w (sub (List.mem_toFinset.mpr hw))
  have h := path_bound p (nd i) off
  rw [len] at h
  unfold Tests.mass
  rw [div_pow]
  field_simp
  rw [Nat.mul_comm (3^_) _] at h
  exact_mod_cast h

end Mettapedia.Combinatorics.WitnessRigidity.Profile
