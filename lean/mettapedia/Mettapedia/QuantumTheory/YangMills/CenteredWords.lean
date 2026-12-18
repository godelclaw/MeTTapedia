import Mettapedia.QuantumTheory.YangMills.CenteredConnectors
import Mettapedia.QuantumTheory.YangMills.V14HypercubicFDCensus
import Mettapedia.QuantumTheory.YangMills.WilsonPathDispersion

/-!
# Ordered paths through centered cells

An offset chooses a translate of the straight crossing. Order the signed
coordinate segments by their ranks, and use the inverse connector with
the same ranks at the far end. The construction works on rectangular
periodic lattices and on their cover. It is equivariant for the signed
permutations used on the curvature and derivative indices.
-/

noncomputable section
set_option autoImplicit false

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.CenteredWords
open CenteredConnectors
open V14HypercubicFDCensus (Hypercubic4)
open WilsonPathDispersion (Letter Word back)

variable {X Y E : Type*} [AddCommGroup X] [AddCommGroup Y] [Group E]

abbrev Field (X E : Type*) := X × Axis → E

def delta (e : Axis → X) (a : Letter) := if a.2 then -e a.1 else e a.1

def read (e : Axis → X) (U : Field X E) (x : X) (a : Letter) : E :=
  if a.2 then (U (x - e a.1, a.1))⁻¹ else U (x, a.1)

def run (e : Axis → X) (U : Field X E) (x : X) : Word → E
  | [] => 1
  | a :: w => read e U x a * run e U (x + delta e a) w

def lengthVec (e : Axis → X) (w : Word) : X := (w.map (delta e)).sum

def gauge (e : Axis → X) (g : X → E) (U : Field X E) : Field X E :=
  fun l => g l.1 * U l * (g (l.1 + e l.2))⁻¹

theorem read_gauge (e : Axis → X) (g : X → E) (U : Field X E) (x : X) (a : Letter) :
    read e (gauge e g U) x a = g x * read e U x a * (g (x + delta e a))⁻¹ := by
  rcases a with ⟨i,_|_⟩ <;> simp [read, delta, gauge, ← sub_eq_add_neg, mul_assoc]

theorem run_gauge (e : Axis → X) (g : X → E) (U : Field X E) (x : X) (w : Word) :
    run e (gauge e g U) x w = g x * run e U x w * (g (x + lengthVec e w))⁻¹ := by
  induction w generalizing x with
  | nil => simp [run, lengthVec]
  | cons a w ih =>
    simp only [run, read_gauge, ih, lengthVec, List.map_cons, List.sum_cons, add_assoc]
    group

theorem straight_back (e : Axis → X) (U : Field X E) (a : Letter) (x : X) (n : ℕ) :
    run e U (x + n • delta e a) (List.replicate n (back a)) =
      (run e U x (List.replicate n a))⁻¹ := by
  have ha (x : X) : read e U (x + delta e a) (back a) = (read e U x a)⁻¹ := by
    rcases a with ⟨i,_|_⟩ <;> simp [read, delta, back, ← sub_eq_add_neg]
  have hb : delta e (back a) = -delta e a := by
    rcases a with ⟨i,_|_⟩ <;> simp [delta, back]
  have happ (x : X) (w : Word) :
      run e U x (w ++ [a]) = run e U x w * read e U (x + lengthVec e w) a := by
    induction w generalizing x with
    | nil => simp [run, lengthVec]
    | cons l w ih => simp [run, ih, lengthVec, add_assoc, mul_assoc]
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [List.replicate_succ, run, add_smul, one_smul, ← add_assoc, ha, hb,
      add_neg_cancel_right, ih, List.replicate_succ', happ]
    simp [lengthVec]

/-- First rank zero, finishing every displacement before starting the next. -/
def segment (i : Axis) (n : ℤ) := List.replicate n.natAbs (i, decide (n < 0))

def connector (p : Choice) : Word :=
  (List.ofFn p.2.symm).flatMap fun i => segment i (p.1 i)

def cross (k : ℕ) (a : Letter) : Word := List.replicate (2*k+1) a

def vector (e : Axis → X) (k : ℕ) (a : Letter) := (2*k+1) • delta e a

/-- The order on the two connectors is tied before any averaging. -/
def path (e : Axis → X) (k : ℕ) (U : Field X E) (x : X) (a : Letter) (p : Choice) : E :=
  run e U x (connector p) * run e U (x + lengthVec e (connector p)) (cross k a) *
    (run e U (x + vector e k a) (connector p))⁻¹

theorem path_gauge (e : Axis → X) (k : ℕ) (g : X → E) (U : Field X E)
    (x : X) (a : Letter) (p : Choice) :
    path e k (gauge e g U) x a p =
      g x * path e k U x a p * (g (x + vector e k a))⁻¹ := by
  have h : lengthVec e (cross k a) = vector e k a := by
    simp [lengthVec, cross, vector]
  simp only [path, run_gauge, h, add_right_comm x (lengthVec e (connector p)) (vector e k a)]
  group

theorem path_back (e : Axis → X) (k : ℕ) (U : Field X E)
    (x : X) (a : Letter) (p : Choice) :
    path e k U (x + vector e k a) (back a) p = (path e k U x a p)⁻¹ := by
  have h : vector e k (back a) = -vector e k a := by
    rcases a with ⟨i,_|_⟩ <;> simp [vector, delta, back]
  unfold path
  rw [h, add_neg_cancel_right, add_right_comm x (vector e k a)]
  unfold vector cross
  rw [straight_back]
  group

theorem segment_vector (e : Axis → X) (i : Axis) (n : ℤ) :
    lengthVec e (segment i n) = n • e i := by
  cases n <;> simp [lengthVec, segment, delta]

theorem connector_vector (e : Axis → X) (p : Choice) :
    lengthVec e (connector p) = ∑ i, p.1 i • e i := by
  have hh (l : List Axis) :
      lengthVec e (l.flatMap fun i => segment i (p.1 i)) =
        (l.map fun i => p.1 i • e i).sum := by
    induction l with
    | nil => simp [lengthVec]
    | cons i l ih =>
      rw [List.flatMap_cons, List.map_cons, List.sum_cons]
      rw [← segment_vector, ← ih]
      simp only [lengthVec, List.map_append, List.sum_append]
  rw [connector, hh, List.map_ofFn, List.sum_ofFn]
  exact Equiv.sum_comp p.2.symm (fun i => p.1 i • e i)

/-- Covariance includes reflections which send positive links to inverse
links based at the opposite endpoint. -/
def letter (h : Hypercubic4) (a : Letter) : Letter :=
  (h.perm a.1, a.2 ^^ h.reflected a.1)

def move (h : Hypercubic4) (p : Choice) : Choice :=
  (fun j => if h.reflected (h.perm.symm j) then -p.1 (h.perm.symm j)
    else p.1 (h.perm.symm j), h.perm.symm.trans p.2)

lemma move_at (h : Hypercubic4) (p : Choice) (i : Axis) :
    (move h p).1 (h.perm i) = if h.reflected i then -p.1 i else p.1 i := by simp [move]

theorem undo (h : Hypercubic4) (p : Choice) : move h.inverse (move h p) = p := by
  apply Prod.ext
  · funext i
    simp [move, Hypercubic4.inverse]
    split <;> simp_all
  · ext i
    simp [move, Hypercubic4.inverse]

def choices (h : Hypercubic4) : Choice ≃ Choice where
  toFun := move h
  invFun := move h.inverse
  left_inv := undo h
  right_inv := fun p => by
    have he : h.inverse.inverse = h := by ext i <;> simp [Hypercubic4.inverse]
    simpa only [he] using undo h.inverse p

theorem mem_paths (h : Hypercubic4) (k : ℕ) (p : Choice) :
    p ∈ paths k ↔ choices h p ∈ paths k := by
  simp only [paths, mem_product, mem_univ, and_true, mem_tile]
  change _ ↔ ∀ i, -(k:ℤ) ≤ (move h p).1 i ∧ (move h p).1 i ≤ k
  constructor
  · intro hp j
    obtain ⟨i,rfl⟩ := h.perm.surjective j
    rw [move_at]
    specialize hp i
    split <;> omega
  · intro hp i
    specialize hp (h.perm i)
    rw [move_at] at hp
    split at hp <;> omega

theorem connector_map (h : Hypercubic4) (p : Choice) :
    (connector p).map (letter h) = connector (move h p) := by
  have hs (i : Axis) :
      (segment i (p.1 i)).map (letter h) = segment (h.perm i) ((move h p).1 (h.perm i)) := by
    rw [move_at, segment, segment, List.map_replicate]
    by_cases h0 : p.1 i = 0
    · simp [h0]
    cases hh : h.reflected i
    · simp [letter, hh]
    · have hlt : decide (-p.1 i < 0) = !decide (p.1 i < 0) := by
        apply Bool.eq_iff_iff.mpr
        simp
        omega
      simp only [letter, hh, ite_true, hlt, Int.natAbs_neg, Bool.xor_true]
  rw [connector, List.map_flatMap, connector]
  change _ = (List.ofFn (h.perm ∘ p.2.symm)).flatMap _
  rw [← List.map_ofFn, List.flatMap_map]
  simp only [hs]

/-- A signed coordinate change, possibly followed by a translation. -/
def Respects (h : Hypercubic4) (e : Axis → X) (f : Axis → Y) (T : X → Y) : Prop :=
  ∀ x a, T (x + delta e a) = T x + delta f (letter h a)

variable {e : Axis → X} {f : Axis → Y} {T : X → Y} {h : Hypercubic4}

theorem Respects.length (ht : Respects h e f T) (x : X) (w : Word) :
    T (x + lengthVec e w) = T x + lengthVec f (w.map (letter h)) := by
  induction w generalizing x with
  | nil => simp [lengthVec]
  | cons a w ih =>
    simp only [lengthVec, List.map_cons, List.sum_cons, ← add_assoc]
    unfold lengthVec at ih
    rw [ih, ht _ _]

theorem Respects.vector_map (ht : Respects h e f T) (x : X) (k : ℕ) (a : Letter) :
    T (x + vector e k a) = T x + vector f k (letter h a) := by
  simpa [lengthVec, vector, cross] using ht.length x (cross k a)

def pull (h : Hypercubic4) (f : Axis → Y) (T : X → Y) (U : Field Y E) : Field X E :=
  fun l => read f U (T l.1) (letter h (l.2,false))

theorem Respects.read_map (ht : Respects h e f T) (U : Field Y E) (x : X) (a : Letter) :
    read e (pull h f T U) x a = read f U (T x) (letter h a) := by
  rcases a with ⟨i,_|_⟩
  · rfl
  · have hh := ht x (i,true)
    cases hi : h.reflected i <;>
      simp [read, pull, letter, delta, hi, ← sub_eq_add_neg] at hh ⊢ <;> simp [hh]

theorem Respects.run_map (ht : Respects h e f T) (U : Field Y E) (x : X) (w : Word) :
    run e (pull h f T U) x w = run f U (T x) (w.map (letter h)) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => rw [run, ht.read_map, ih, ht _ _, List.map_cons, run]

theorem Respects.path_map (ht : Respects h e f T) (k : ℕ) (U : Field Y E)
    (x : X) (a : Letter) (p : Choice) :
    path e k (pull h f T U) x a p = path f k U (T x) (letter h a) (move h p) := by
  simp only [path, ht.run_map, ht.length, ht.vector_map, connector_map, cross, List.map_replicate]

/-- Agreement with the square-move evaluation on the usual cubic tori. -/
theorem run_eval {n : ℕ} (U : SU2WilsonAveragedBlock.Field n)
    (x : StrongCouplingCrossing.Site 4 n) (w : Word) :
    run StrongCouplingCrossing.step U x w = WilsonPathDispersion.eval U x w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [run, WilsonPathDispersion.eval, ih]
    rcases a with ⟨i,_|_⟩ <;>
      simp [read, WilsonPathDispersion.bond, WilsonPathDispersion.move, delta, ← sub_eq_add_neg]

def basis (i : Axis) : Site := Pi.single i (1 : ℤ)

theorem displacement (p : Choice) : lengthVec basis (connector p) = p.1 := by
  ext i
  simp [connector_vector, basis, Finset.sum_apply, Pi.single_apply]

private theorem direction (p : Choice) (a : Letter) (ha : a ∈ connector p) :
    a.2 = decide (p.1 a.1 < 0) := by
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp ha
  exact (List.mem_replicate.mp h).2.symm ▸ rfl

private theorem signs (p : Choice) (i : Axis) (w : Word) (hw : ∀ a ∈ w, a ∈ connector p) :
    (0 ≤ p.1 i → 0 ≤ lengthVec basis w i) ∧ (p.1 i < 0 → lengthVec basis w i ≤ 0) := by
  induction w with
  | nil => simp [lengthVec]
  | cons a w ih =>
    obtain ⟨hp, hn⟩ := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    have ha := direction p a (hw a (List.mem_cons_self ..))
    rw [show lengthVec basis (a::w) = delta basis a + lengthVec basis w by
          simp [lengthVec], Pi.add_apply]
    by_cases h : i = a.1
    · subst i
      unfold delta
      rw [ha]
      constructor
      · intro h'
        simp [basis, not_lt.mpr h']
        linarith only [hp h']
      · intro h'
        simp [basis, h']
        linarith only [hn h']
    · have h0 : delta basis a i = 0 := by
        unfold delta
        split <;> simp [basis, h]
      rw [h0, zero_add]
      exact ⟨hp, hn⟩

private theorem occurs (w : Word) (i : Axis) (h : lengthVec basis w i ≠ 0) :
    ∃ a ∈ w, a.1 = i := by
  by_contra! hh
  apply h
  clear h
  induction w with
  | nil => simp [lengthVec]
  | cons a w ih =>
    have hn := (hh a (List.mem_cons_self ..)).symm
    have hz : delta basis a i = 0 := by
      unfold delta
      split <;> simp [basis, hn]
    rw [show lengthVec basis (a::w) = delta basis a + lengthVec basis w by
          simp [lengthVec], Pi.add_apply, hz, zero_add]
    exact ih fun b hb => hh b (List.mem_cons_of_mem _ hb)

theorem ordered (p : Choice) :
    (connector p).Pairwise fun a b => p.2 a.1 ≤ p.2 b.1 := by
  rw [connector, List.pairwise_flatMap, List.pairwise_ofFn]
  refine ⟨fun i _ => List.pairwise_replicate.mpr (.inr le_rfl), ?_⟩
  intro i j hij a ha b hb
  rw [(List.mem_replicate.mp ha).2, (List.mem_replicate.mp hb).2]
  simpa using hij.le

/-- Prefixes satisfy the coordinate-order constraint used
to count exceptional site encounters. -/
theorem prefix_visits (p : Choice) (w t : Word) (he : connector p = w ++ t) :
    Visits p.1 p.2 (lengthVec basis w) := by
  intro i
  have hadd (j : Axis) : p.1 j = lengthVec basis w j + lengthVec basis t j := by
    conv => lhs; rw [← displacement p, he]
    simp only [lengthVec, List.map_append, List.sum_append, Pi.add_apply]
  constructor
  · have hs := signs p i w (fun a ha => by simp [he, ha])
    have ht := signs p i t (fun a ha => by simp [he, ha])
    have := hadd i
    omega
  · intro hn j hj
    suffices ht : lengthVec basis t j = 0 by rw [hadd j, ht, add_zero]
    by_contra ht
    obtain ⟨a, ha, hi⟩ := occurs w i hn
    obtain ⟨b, hb, hj'⟩ := occurs t j ht
    have hh := ordered p
    rw [he, List.pairwise_append] at hh
    exact hj.not_ge (by simpa only [hi, hj'] using hh.2.2 a ha b hb)

end Mettapedia.QuantumTheory.YangMills.CenteredWords
