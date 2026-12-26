import Mettapedia.Combinatorics.WitnessRigidity.ProfileIncidence
import Mathlib.Data.Fintype.Option

/-!
# Counting columns by monochromatic edge marks

A subdivision vertex has two choices if its endpoints agree and
one otherwise. Record the extra choice by marking the edge. For a
subset of edges the resulting count is the three-state ferromagnetic
Potts partition function with monochromatic weight two.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Profile
open Finset Sum DynamicCover
open scoped Classical

variable {A B C : Type*}

theorem hits_injection [Fintype A] [Fintype B] {p : A → Prop} {q : B → Prop}
    (f : A → B) (ok : ∀ a, p a → q (f a))
    (inj : ∀ a b, p a → p b → f a = f b → a = b) : hits p ≤ hits q :=
  card_le_card_of_injOn f (fun a ha => mem_filter.mpr ⟨mem_univ _, ok a (mem_filter.mp ha).2⟩)
    (fun a ha b hb => inj a b (mem_filter.mp ha).2 (mem_filter.mp hb).2)

theorem hits_copies [Fintype A] [Fintype B] [Fintype C] {p : A → Prop} {q : B → Prop}
    (f : C → A → B) (ok : ∀ c a, p a → q (f c a))
    (inj : ∀ c d a b, p a → p b → f c a = f d b → c = d ∧ a = b) :
    Fintype.card C * hits p ≤ hits q := by
  have h := hits_injection (p := fun ca : C × A => p ca.2) (q := q)
    (fun ca => f ca.1 ca.2) (fun ca => ok ca.1 ca.2)
    (fun ca db ha hb e => Prod.ext (inj _ _ _ _ ha hb e).1 (inj _ _ _ _ ha hb e).2)
  rw [hits_sum, Fintype.sum_prod_type] at h
  change (∑ _ : C, ∑ a, if p a then 1 else 0) ≤ _ at h
  rwa [sum_const, card_univ, nsmul_eq_mul, ← hits_sum] at h

theorem hits_split [Fintype A] (p q : A → Prop) :
    hits p = hits (fun a => p a ∧ q a) + hits (fun a => p a ∧ ¬q a) := by
  simp only [hits_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  split_ifs <;> first | omega | tauto

abbrev World (R : Type*) := (Root R → Colour) × (Edge R → Bool)

namespace Tree

variable {R : Type*} {n : ℕ} (T : Tree R n)

def Mono (z : World R) (b : Edge R) :=
  z.1 (T.base b false) = z.1 (T.base b true)

def Legal (s : Finset (Edge R)) (z : World R) :=
  ∀ b, z.2 b = true → b ∈ s ∧ T.Mono z b

theorem mono_iff {z : World R} {b : Edge R} (a : Bool) :
    T.Mono z b ↔ z.1 (T.base b a) = z.1 (T.base b (!a)) := by
  cases a <;> simp [Mono, eq_comm]

theorem mono_link {z : World R} {x : Root R} {i : Colour} :
    T.Mono z (T.link x i) ↔ z.1 x = z.1 (T.hop i x) := by
  rw [T.mono_iff x.1, base_link, other_base]

def mark (a b c : Colour) : Bool := decide (a = b ∧ c = a+1)

theorem mark_unique (a b c d : Colour) (ac : a ≠ c) (bc : b ≠ c)
    (ad : a ≠ d) (bd : b ≠ d) (e : mark a b c = mark a b d) : c = d := by
  decide +revert

def record (y : Site R → Colour) : World R :=
  (fun x => y (inl x), fun b =>
    mark (y (inl (T.base b false))) (y (inl (T.base b true))) (y (inr b)))

theorem end_ne {y : Site R → Colour} (h : Proper T.adj y) (b : Edge R) (a : Bool) :
    y (inl (T.base b a)) ≠ y (inr b) := h _ _ (T.link_base b a)

theorem record_inj {y y' : Site R → Colour} (h : Proper T.adj y) (h' : Proper T.adj y')
    (e : T.record y = T.record y') : y = y' := by
  have roots : ∀ x, y (inl x) = y' (inl x) := congrFun (congrArg Prod.fst e)
  funext v
  cases v with
  | inl x => exact roots x
  | inr b =>
    apply mark_unique _ _ _ _ (T.end_ne h b false) (T.end_ne h b true)
    · rw [roots]; exact T.end_ne h' b false
    · rw [roots]; exact T.end_ne h' b true
    · have eq := congrFun (congrArg Prod.snd e) b
      simpa only [record, roots] using eq

variable [Fintype R]

noncomputable def Z (s : Finset (Edge R)) := hits (T.Legal s)

theorem columns_le : hits (Proper T.adj) ≤ T.Z univ := by
  apply hits_injection T.record _ (fun _ _ => T.record_inj)
  intro y _ b hb
  exact ⟨mem_univ _, ((of_decide_eq_true hb) : y (inl (T.base b false)) =
    y (inl (T.base b true)) ∧ y (inr b) = y (inl (T.base b false)) + 1).1⟩

theorem Z_empty : T.Z ∅ ≤ 3 ^ Fintype.card (Root R) := by
  have h (z : World R) (g : T.Legal ∅ z) (b : Edge R) : z.2 b = false := by
    cases e : z.2 b with
    | false => rfl
    | true => exact False.elim (notMem_empty _ (g b e).1)
  have f := hits_injection (p := T.Legal ∅) (q := fun _ : Root R → Colour => True)
    Prod.fst (fun _ _ => trivial)
    (fun a b ha hb e => Prod.ext e (funext fun i => (h a ha i).trans (h b hb i).symm))
  simpa [Z, hits, Fintype.card_fun] using f

theorem insert_le {s : Finset (Edge R)} (b : Edge R) :
    T.Z (insert b s) ≤ T.Z s + hits (fun z => T.Legal s z ∧ T.Mono z b) := by
  unfold Z
  rw [hits_split _ (fun z => z.2 b = false)]
  apply Nat.add_le_add
  · apply hits_sub
    rintro z ⟨h, e⟩ c hc
    exact ⟨(mem_insert.mp (h c hc).1).resolve_left (by rintro rfl; rw [hc] at e; contradiction), (h c hc).2⟩
  let erase := fun z : World R => (z.1, fun c => if c = b then false else z.2 c)
  apply hits_injection erase
  · rintro z ⟨h, e⟩
    refine ⟨?_, (h b (by simpa using e)).2⟩
    intro c p
    have ne : c ≠ b := by rintro rfl; simp [erase] at p
    obtain ⟨m, same⟩ := h c (by simpa [erase, ne] using p)
    exact ⟨(mem_insert.mp m).resolve_left ne, same⟩
  · rintro a d ⟨_, ha⟩ ⟨_, hd⟩ e
    refine Prod.ext (show a.1 = d.1 from by simpa [erase] using congrArg Prod.fst e) (funext fun c => ?_)
    by_cases ne : c = b
    · subst c; simp_all only [Bool.not_eq_false]
    · simpa [erase, ne] using congrFun (congrArg Prod.snd e) c

end Tree
end Mettapedia.Combinatorics.WitnessRigidity.Profile
