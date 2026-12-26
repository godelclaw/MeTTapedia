import Mettapedia.Combinatorics.WitnessRigidity.ProfileStraight
import Mettapedia.Combinatorics.WitnessRigidity.ProfileIncidence
import Mathlib.Data.List.Infix

/-!
# Many individually realisable lists on a subdivided cubic graph

In a system avoiding long propagating paths, a shortest sequence
of implications cannot revisit a vertex. In particular every allowed
colour is attained. The long paths tested all start and end at roots.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Profile.Tree
open DynamicCover Finset Sum
open scoped Classical

variable {R : Type*} {n m : ℕ} (T : Tree R n)
variable {u : Site R → Colour} [Fintype R]

theorem short_path (free : (paths (T.route m)).Avoid univ u)
    {x : Root R} {l : List (Site R)} (ok : (inl x :: l).IsChain T.adj)
    (str : Straight (inl x :: l)) (run : Propagates (inl x :: l) u) :
    ∃ w, Reduced w ∧ inl x :: l <+: T.walk x w ∧
      2*w.length ≤ (inl x :: l : List (Site R)).length ∧ w.length ≤ m := by
  obtain ⟨w, red, pre, short⟩ := T.read_path x l ok str
  refine ⟨w, red, pre, short, ?_⟩
  by_contra! h
  have good : w.take m ∈ words m := mem_words.mpr ⟨by simp [h.le], red.take m⟩
  apply free (⟨w.take m, good⟩, x) (subset_univ _)
  obtain ⟨c, hc⟩ := run
  refine ⟨c, ?_⟩
  change Run u c (T.walk x (w.take m))
  rw [walk_take]
  have cut := run_take hc (2*m+1)
  have size : 2*m+1 ≤ (inl x :: l : List (Site R)).length := by omega
  rw [List.prefix_iff_eq_take.mp pre, List.take_take, Nat.min_eq_left size] at cut
  exact cut

theorem path_simple (le : m+1 ≤ n) (free : (paths (T.route m)).Avoid univ u)
    {a : Site R} {l : List (Site R)} (ok : (a :: l).IsChain T.adj)
    (str : Straight (a :: l)) (run : Propagates (a :: l) u) : (a :: l).Nodup := by
  match a, l with
  | inl x, l =>
    obtain ⟨w, red, pre, _, size⟩ := T.short_path free ok str run
    exact pre.nodup (T.simple red (by omega) x).2
  | inr _, [] => simp
  | inr _, inr _ :: _ => exact False.elim (List.isChain_cons_cons.mp ok).1
  | inr b, inl x :: l =>
    obtain ⟨inc, tail⟩ := List.isChain_cons_cons.mp ok
    change T.link x b.2 = b at inc
    obtain ⟨c, d, _, _, hr⟩ := run
    obtain ⟨w, red, pre, short, size⟩ :=
      T.short_path free tail (straight_tail str) ⟨d, hr⟩
    have extend : Reduced (b.2 :: w) :=
      reduced_cons.mpr ⟨T.no_repeat str pre short inc, red⟩
    have simple := (T.simple extend (by simp; omega) (T.hop b.2 x)).2
    rw [walk, link_hop, inc, hop_inv] at simple
    exact (List.cons_prefix_cons.mpr ⟨rfl, pre⟩).nodup simple.tail

theorem full (le : m+1 ≤ n) (free : (paths (T.route m)).Avoid univ u) :
    Full T.adj u := by
  apply full_of_safe T.symmetric
  intro a h
  obtain ⟨l, ok, last, str⟩ := shortcut Prod.fst force_turn h
  have nd := T.path_simple le free
    (List.isChain_map_of_isChain Prod.fst (fun _ _ h => h.1) ok) str ⟨_, chain_run ok⟩
  cases l with
  | nil =>
    have e : a = other a := last
    have k := congrArg Prod.snd e
    simp [other] at k
  | cons b t =>
    apply (List.nodup_cons.mp nd).1
    have e : other a ∈ b :: t := by
      rw [← last, List.getLast_cons_cons]
      exact List.getLast_mem (by simp)
    exact List.mem_map.mpr ⟨_, e, rfl⟩

theorem full_count (le : m+1 ≤ n) {r : ℝ} (hr : 0 < r)
    (test : (↑(3 * 2^m * (m+1) : ℕ) : ℝ) * (3 * (2/3 : ℝ)^(2*m+1)) ≤
      (1-r) * r^(2*m)) :
    (3*r)^Fintype.card (Site R) ≤ (hits (Full T.adj) : ℝ) := by
  apply (T.abundance (Nat.le_of_succ_le le) hr test).trans
  exact_mod_cast hits_sub (fun _ h => T.full le h)

end Mettapedia.Combinatorics.WitnessRigidity.Profile.Tree
