import PairCounts

/-!
# Four full scores of one quarter when neither sign has a majority
-/

namespace SignedFaces.Cube

open Finset Incidence Five

variable {S : Row} {a : Z → ℚ} {c : ℚ} {i j : I} {x y z : Z}

theorem triple_away (d : z i = 1) (l : 3 ≤ wt z) : away i z := by
  have E : supp z = univ.erase i := by
    apply eq_of_subset_of_card_le
    · intro j m
      exact mem_erase.mpr ⟨fun q => (mem_supp _ _).mp m (q.symm ▸ d),mem_univ _⟩
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    exact l
  exact fun j n => (mem_supp _ _).mp (E.symm ▸ mem_erase.mpr ⟨n,mem_univ j⟩)

variable (h : Nine S a c)
include h

theorem Nine.under (f : EvenAt S i) : Free S {i} := by
  intro z m
  obtain ⟨p,q⟩ := mem_filter.mp m
  by_contra v
  have r : away i z := fun j n e => v ⟨j,by simpa using n,e⟩
  have e : z i = 1 := by
    by_contra d
    exact q (fun j => if b : j = i then by rw [b]; exact d else r j b)
  exact h.no_missing f p e r

theorem Nine.active (f : EvenAt S i) : (keep S i 1).card = 6 := by
  have := split_length S i 1
  have := h.size
  have := f 1
  omega

theorem Nine.everywhere (f : ∀ i, EvenAt S i) : Thin S := by
  intro z m
  obtain ⟨p,q⟩ := mem_filter.mp m
  obtain ⟨i,t⟩ := vanished q
  exact le_of_not_gt fun l => h.no_missing (f i) p t (triple_away t l)

theorem Nine.four_full (f : ∀ i, EvenAt S i) :
    (top S).card = 4 ∧ ∀ z ∈ top S, score a z * 4 = 1 := by
  have d := h.everywhere f
  have q (i : I) := (active_count S i).trans (h.active (f i))
  have p := part S
  have hs := h.size
  have l : 3 ≤ (top S).card := by
    have mass' := mass (lower S)
    have r : ∑ i, (keep (lower S) i 1).card = 4 * (6 - (top S).card) := by
      rw [sum_const_nat (m := 6 - (top S).card) (fun i _ => by have := q i; omega)]
      simp
    have w : ∑ z ∈ lower S, wt z ≤ (lower S).card * 2 :=
      (sum_le_sum d).trans (by simp)
    rw [← mass',r] at w
    omega
  have three : (top S).card ≠ 3 := h.not_three d
  have upper : (top S).card ≤ 5 := by
    by_contra! e
    have := q 0
    have s := no_constant_pair (lower S) (by
      intro z m i
      by_contra u
      have v := card_pos.mpr (show (keep (lower S) i 1).Nonempty from
        ⟨z,mem_filter.mpr ⟨m,u⟩⟩)
      have := q i
      omega)
    omega
  have size : (top S).card = 4 := by
    by_contra n
    have five : (top S).card = 5 := by omega
    exact h.not_five five (free_through d (fun i => by have := q i; omega))
  obtain ⟨i,j,n,g⟩ := one_free d (by omega)
  exact ⟨size,h.four_pair n g size.le⟩

theorem Nine.mild (m : Mild S) : (top S).card = 4 ∧ ∀ z ∈ top S, score a z * 4 = 1 := by
  by_cases q : ∀ i, EvenAt S i
  · exact h.four_full q
  push Not at q
  obtain ⟨i,v⟩ := q
  exact h.tight_full ((h.cases m i).resolve_right v)

theorem Nine.split (m : Mild S) (f : Free S {i}) (u : Letter) (d : u ≠ 1) :
    (hits (top S) i u).card = 2 := by
  let x : Z := fun _ => u
  have p := h.marginal f (by
    intro v; have := congrArg Finset.card v; simp [I] at this) (x := x) (fun _ => d)
  rw [show cell S {i} x = hits (top S) i u from filter_congr (fun z _ => by simp [x]),
    card_singleton,pow_one] at p
  have e := (h.mild m).2
  have w : (∑ z ∈ hits (top S) i u, score a z) * 4 = (hits (top S) i u).card := by
    rw [sum_mul,sum_congr rfl (g := fun _ => 1) (fun z hz => e z (mem_filter.mp hz).1)]
    simp
  exact_mod_cast (show ((hits (top S) i u).card : ℚ) = 2 by linarith)

theorem Nine.both (m : Mild S) (f : EvenAt S i) (u : Letter) (d : u ≠ 1) :
    (hits (lower S) i u).card = 1 := by
  have e : hits (top S) i u = (hits S i u).filter dense := by
    ext z; simp [hits,top,and_right_comm]
  have r : hits (lower S) i u = (hits S i u).filter fun z => ¬dense z := by
    ext z; simp [hits,lower,and_right_comm]
  have t := card_filter_add_card_filter_not (s := hits S i u) dense
  rw [← e,← r,f,h.split m (h.under f) u d] at t
  omega

end SignedFaces.Cube
