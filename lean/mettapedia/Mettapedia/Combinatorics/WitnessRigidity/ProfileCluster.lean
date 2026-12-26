import Mettapedia.Combinatorics.WitnessRigidity.ProfileConnection

/-!
# A finite upper bound on the chance of a long marked path

Use disjoint pairs of consecutive edges. For each pair the five-copy
injection leaves the remaining path marked. A connection across a
missing edge would close a cycle, so it requires a long marked path.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Profile.Tree
open DynamicCover Finset
open scoped Classical

variable {R : Type*} {n : ℕ} (T : Tree R n)

theorem walk_end (x : Root R) (l : List Colour) :
    (follow T.hop x l).2 = follow T.gen x.2 l := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => rw [follow, follow, ih]; rfl

theorem edges_take (x : Root R) (l : List Colour) (m : ℕ) :
    T.edges x (l.take m) = (T.edges x l).take m := by
  induction l generalizing m x with
  | nil => simp [edges]
  | cons i l ih => cases m <;> simp [edges, ih]

theorem long_path {z : World R} {s : Finset (Edge R)} {b : Edge R} (absent : b ∉ s)
    (legal : T.Legal s z) (p : T.Reach z (T.base b false) (T.base b true)) {m : ℕ}
    (le : m ≤ n) : ∃ w ∈ words m, Marked z (T.edges (T.base b true) w) := by
  obtain ⟨l, r, h, e⟩ := p
  have ne : ¬Starts b.2 l := by
    intro start
    cases l with
    | nil => exact start
    | cons i l =>
      change b.2 = i at start
      subst i
      exact absent (legal b (h b (by simp [edges, link_base]))).1
  have size : m ≤ l.length := by
    by_contra! a
    have eq : follow T.hop (T.base b false) (b.2 :: l) = T.base b false := by
      rw [follow, hop_base]
      exact e
    have closed := congrArg Prod.snd eq
    rw [walk_end] at closed
    have := T.free _ _ (reduced_cons.mpr ⟨ne, r⟩) (by rw [List.length_cons]; omega) closed
    contradiction
  refine ⟨l.take m, mem_words.mpr ⟨by simp [size], r.take m⟩, ?_⟩
  rw [edges_take]
  exact fun a ha => h a (List.mem_of_mem_take ha)

variable [Fintype R]

theorem marked_bound (s : Finset (Edge R)) {l : List Colour} {t : ℕ}
    (red : Reduced l) (len : l.length = 2*t) (le : 2*t ≤ n) (x : Root R) :
    5^t * hits (fun z => T.Legal s z ∧ Marked z (T.edges x l)) ≤ T.Z s := by
  induction t generalizing l x with
  | zero =>
    have e : l = [] := by simpa using len
    simp [e, edges, Marked, Z]
  | succ t ih =>
    match l with
    | [] => simp at len
    | [_] => simp at len; omega
    | i :: j :: w =>
      have ne : i ≠ j := (List.isChain_cons_cons.mp red).1
      have tail : Reduced w := (reduced_cons.mp (reduced_cons.mp red).2).2
      have size : w.length = 2*t := by simp only [List.length_cons] at len; omega
      let y := T.hop i x
      have far : ∀ b ∈ T.edges (T.hop j y) w, b ≠ T.link y b.2 := by
        intro b hb e
        have h := T.no_return (reduced_cons.mp red).2
          (by simp only [List.length_cons] at len ⊢; omega) y
        have eq : T.base b y.1 = y :=
          (congrArg (fun c => T.base c y.1) e).trans (T.base_link y b.2)
        exact h (eq ▸ T.both_nodes hb y.1)
      have bound := T.star_bound y i j ne s _ far
      have e : T.link y i = T.link x i := T.link_hop x i
      rw [e] at bound
      rw [pow_succ, Nat.mul_assoc, edges, edges]
      exact (Nat.mul_le_mul_left _ bound).trans
        (ih tail size (by omega) (T.hop j y))

theorem cluster_bound (s : Finset (Edge R)) {b : Edge R} (absent : b ∉ s)
    {t : ℕ} (le : 2*t ≤ n) :
    5^t * hits (fun z => T.Legal s z ∧ T.Reach z (T.base b false) (T.base b true)) ≤
      (3 * 4^t) * T.Z s := by
  let p := fun w z => T.Legal s z ∧ Marked z (T.edges (T.base b true) w)
  have covers (z : World R) (h : T.Legal s z ∧ T.Reach z (T.base b false) (T.base b true)) :
      ∃ w ∈ words (2*t), p w z := by
    obtain ⟨w, hw, mark⟩ := T.long_path absent h.1 h.2 le
    exact ⟨w, hw, h.1, mark⟩
  apply (Nat.mul_le_mul_left _ (union_bound _ _ _ covers)).trans
  rw [Finset.mul_sum]
  have bound (w : List Colour) (hw : w ∈ words (2*t)) : 5^t * hits (p w) ≤ T.Z s := by
    obtain ⟨len, red⟩ := mem_words.mp hw
    exact T.marked_bound s red len le _
  apply (sum_le_sum bound).trans
  rw [sum_const, nsmul_eq_mul]
  apply Nat.mul_le_mul_right
  simpa only [Nat.cast_id, pow_mul, show (2:ℕ)^2 = 4 from rfl] using words_card (2*t)

end Mettapedia.Combinatorics.WitnessRigidity.Profile.Tree
