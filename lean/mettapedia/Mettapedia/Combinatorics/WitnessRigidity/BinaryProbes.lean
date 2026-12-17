import Mettapedia.Combinatorics.WitnessRigidity.BlockSharing

/-!
# Triangular witnesses from binary observations

A sequence of row pairs and observations forms a triangular
matrix when the next pair agrees on every previous observation
and differs on the new one. The order can record a common fiber
before or after more global witnesses.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

variable {X Y : Type*} {A B C : Set (X → Bool)} {V : Finset (X → Bool)}
  {W U : Set X} {k m n : ℕ} {f : X → Bool}

def Agree (A : Set (X → Bool)) (x y : X) := ∀ f ∈ A, f x = f y

inductive Probes : Set (X → Bool) → Set X → ℕ → Prop
  | start (A : Set (X → Bool)) (W : Set X) : Probes A W 0
  | next {A : Set (X → Bool)} {W : Set X} {n : ℕ} {x y : X} {f : X → Bool}
      (l : x ∈ W) (r : y ∈ W) (read : f ∈ A) (diff : f x ≠ f y)
      (prev : Probes {g | g ∈ A ∧ g x = g y} W n) : Probes A W (n+1)

theorem Probes.mono (h : Probes A W n) (sub : A ⊆ B) (inc : W ⊆ U) : Probes B U n := by
  induction h generalizing B U with
  | start => exact .start _ _
  | next l r g d _ ih =>
    exact .next (inc l) (inc r) (sub g) d (ih (fun _ hw => ⟨sub hw.1,hw.2⟩) inc)

theorem Probes.limit (h : Probes A W n) (le : k ≤ n) : Probes A W k := by
  induction h with
  | start =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact .start _ _
  | @next A W n x y g l r mem d q ih =>
    rcases le.eq_or_lt with rfl|e
    · exact .next l r mem d q
    exact (ih (Nat.le_of_lt_succ e)).mono (fun _ a => a.1) (Set.Subset.refl _)

/-- The second set of observations can be tested on a single
fiber of the first set, even when the sensors overlap. -/
theorem Probes.append (h : Probes A W m) (g : Probes B U n)
    (inc : U ⊆ W) (same : ∀ x ∈ U, ∀ y ∈ U, Agree A x y)
    (sub : A ⊆ C) (sub' : B ⊆ C) : Probes C W (m+n) := by
  induction g generalizing C with
  | start => exact h.mono sub (Set.Subset.refl _)
  | next l r mem d _ ih =>
    exact .next (inc l) (inc r) (sub' mem) d (ih inc same
      (fun f a => ⟨sub a,same _ l _ r f a⟩) (fun _ a => ⟨sub' a.1,a.2⟩))

def Supplied (V : Finset (X → Bool)) (f : X → Bool) :=
  (∀ x y, f x = f y) ∨ ∃ g ∈ V, ∀ x y, g x = g y → f x = f y

theorem Supplied.mono {U : Finset (X → Bool)} (h : Supplied V f) (s : V ⊆ U) :
    Supplied U f := by
  rcases h with c|⟨g,m,e⟩
  · exact .inl c
  exact .inr ⟨g,s m,e⟩

theorem Probes.sources (h : Probes A W n) (s : ∀ f ∈ A, Supplied V f) :
    n ≤ V.card := by
  classical
  induction h generalizing V with
  | start => exact Nat.zero_le _
  | @next A W n x y f _ _ m d _ ih =>
    obtain ⟨g,hg,e⟩ := (s f m).resolve_left (fun c => d (c x y))
    have diff : g x ≠ g y := mt (e x y) d
    rw [← card_erase_add_one hg]
    apply Nat.succ_le_succ
    apply ih
    rintro u ⟨p,q⟩
    rcases s u p with c|⟨v,hv,r⟩
    · exact .inl c
    by_cases b : v = g
    · subst v
      left
      intro i j
      by_cases a : g i = g j
      · exact r i j a
      have law : ∀ a b c d : Bool, a ≠ b → c ≠ d →
          (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by decide
      rcases law _ _ _ _ a diff with ⟨l,k⟩|⟨l,k⟩
      · exact (r _ _ l).trans (q.trans (r _ _ k).symm)
      exact (r _ _ l).trans (q.symm.trans (r _ _ k).symm)
    exact .inr ⟨v,mem_erase.mpr ⟨b,hv⟩,r⟩

theorem Probes.card (h : Probes (↑V : Set (X → Bool)) W n) : n ≤ V.card :=
  h.sources (fun f hf => .inr ⟨f,hf,fun _ _ => id⟩)

theorem Probes.gain (h : Probes A U n) (sub : A ⊆ B) (inc : U ⊆ W)
    (read : f ∈ B) {x y : X} (l : x ∈ W) (r : y ∈ W) (d : f x ≠ f y)
    (fixed : ∀ i ∈ U, ∀ j ∈ U, f i = f j) :
    Probes B W (n+1) := by
  have one : Probes {f} W 1 := .next l r rfl d (.start _ _)
  rw [add_comm]
  exact one.append h inc (fun i a j b g e => by
    obtain rfl := Set.mem_singleton_iff.mp e
    exact fixed i a j b) (Set.singleton_subset_iff.mpr read) sub

theorem many_probes (y : X → Y) (read : ∀ x z, Agree A x z → y x = y z) (s : Finset Y)
    (hit : ∀ i ∈ s, ∃ x ∈ W, y x = i) (many : 2^k < s.card) : Probes A W (k+1) := by
  classical
  have sep {W : Set X} {s : Finset Y} (h : ∀ i ∈ s, ∃ x ∈ W, y x = i)
      (p : 1 < s.card) : ∃ f ∈ A, ∃ x ∈ W, ∃ z ∈ W, f x ≠ f z := by
    obtain ⟨i,hi,j,hj,d⟩ := one_lt_card.mp p
    obtain ⟨x,hx,rfl⟩ := h _ hi
    obtain ⟨z,hz,rfl⟩ := h _ hj
    have ne := mt (read x z) d
    unfold Agree at ne
    push Not at ne
    obtain ⟨f,m,g⟩ := ne
    exact ⟨f,m,x,hx,z,hz,g⟩
  induction k generalizing s W with
  | zero =>
    obtain ⟨f,m,x,hx,z,hz,d⟩ := sep hit many
    exact .next hx hz m d (.start _ _)
  | succ k ih =>
    obtain ⟨f,m,x,hx,z,hz,d⟩ := sep hit
      ((Nat.one_le_pow _ _ (by decide : 0 < 2)).trans_lt many)
    let side (b : Bool) := s.filter (fun i => ∃ j ∈ W, f j = b ∧ y j = i)
    have big : ∃ b, 2^k < (side b).card := by
      have sub : s ⊆ side false ∪ side true := by
        intro i hi
        obtain ⟨u,hu,e⟩ := hit i hi
        have g : i ∈ side (f u) := mem_filter.mpr ⟨hi,u,hu,rfl,e⟩
        cases a : f u
        · exact mem_union_left _ (a ▸ g)
        exact mem_union_right _ (a ▸ g)
      have := (card_le_card sub).trans (card_union_le _ _)
      by_contra! p
      rw [pow_succ] at many
      have := p false
      have := p true
      omega
    obtain ⟨b,hb⟩ := big
    let V := {u | u ∈ W ∧ f u = b}
    have p : ∀ i ∈ side b, ∃ u ∈ V, y u = i := by
      intro i hi
      obtain ⟨u,g,a,e⟩ := (mem_filter.mp hi).2
      exact ⟨u,⟨g,a⟩,e⟩
    exact (ih _ p hb).gain (Set.Subset.refl _) (fun _ hw => hw.1) m hx hz d
      (fun _ hw _ hu => hw.2.trans hu.2.symm)

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
