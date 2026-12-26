import Mettapedia.Combinatorics.WitnessRigidity.DynamicCoverBalance

/-!
# An exponential lower bound with arbitrary sharing

For each m > 0 there is a 3-CNF formula on 882m variables
with 2904m clauses. Any decomposable circuit computing its model set,
even with arbitrary predicates on up to 4m bits as leaves, needs at
least (3/2)^m distinct gates. The same argument bounds coverage of
the test distribution for any sound underapproximation.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
open Finset

open Sum
open scoped Classical

theorem flip_invalid {V : Type*} [DecidableEq V] (E : V → V → Prop)
    (x : V → Colour) (v : V) (i : Colour) :
    ¬ Valid E (flipAt (v,i) (encode x)) := by
  rintro ⟨y, _, eq⟩
  have e := congrFun eq (v,i)
  by_cases same : x v = y v
  · simp [flipAt, encode, same] at e
  by_cases h : x v = i
  · have ne : y v ≠ i := fun t => same (h.trans t.symm)
    have bad := congrFun eq (v,y v)
    simp [flipAt, ne, encode, same] at bad
  · have bad := congrFun eq (v,x v)
    simp [flipAt, h, encode, Ne.symm same] at bad

namespace Network
variable {R B S : Type*} [Fintype R] [DecidableEq R] [DecidableEq B]
  {G : Network R B} {m limit : ℕ}

def anchor (B : Type*) (v : R) : Vars R B := (inl v, 0)

omit [Fintype R] [DecidableEq R] [DecidableEq B] in
theorem anchor_inj : Function.Injective (anchor (R := R) B) := by
  intro i j h
  exact Sum.inl.inj (congrArg Prod.fst h)

variable (C : DAG (Vars R B) S limit)

theorem chosen_eq (g : S) : chosen (C.mask g) = C.marks (anchor B) g := by
  ext r
  unfold chosen DAG.marks
  rw [mem_filter, mem_filter]
  simp [marked, DAG.mask, anchor]

variable [Fintype S]

/-- Every part is indexed by a gate, even when it occurs in many
different outer contexts. The circuit need only be sound. -/
theorem gate_cover (size : Fintype.card R = 6*m) (cap : limit ≤ 4*m)
    (root : S) (sound : ∀ b, C.yes root b → Models G.formula b) (b : Bits (R ⊕ B))
    (ok : C.yes root b) :
    ∃ g ∈ (univ.filter fun g => Balanced (C.mask g) m), C.Live (C.yes root) g b := by
  have crit : Sensitive (C.yes root) (anchor B) b := by
    intro v bad
    obtain ⟨x, _, rfl⟩ := (G.models_iff _).mp (sound _ ok)
    exact flip_invalid _ x (inl v) 0 ((G.models_iff _).mp (sound _ bad))
  obtain ⟨g, lo, hi, live⟩ := C.from_root anchor_inj crit cap (by omega) rfl ok
  refine ⟨g, mem_filter.mpr ⟨mem_univ _, ?_⟩, live⟩
  rw [Balanced, chosen_eq, card_compl, size]
  omega

theorem coverage (connected : G.Connects m) (size : Fintype.card R = 6*m)
    (cap : limit ≤ 4*m) (root : S) (sound : ∀ b, C.yes root b → Models G.formula b) :
    3^m * hits (fun x => C.yes root (encode (G.paint x))) ≤
      Fintype.card (R → Colour) * (Fintype.card S * 2^m) := by
  classical
  let parts := univ.filter fun g => Balanced (C.mask g) m
  have bound : ∀ g ∈ parts, Replaceable (Models G.formula) (C.mask g) (C.Live (C.yes root) g) := by
    intro g _
    have h : Recombines (Models G.formula) (C.mask g) (C.Live (C.yes root) g) :=
      fun x y hx hy => sound _ (C.live_recombines _ g x y hx hy)
    exact h.replaceable
  have mid := partial_cover connected parts C.mask (C.Live (C.yes root))
    (fun x => C.yes root (encode (G.paint x))) (fun _ hg => (mem_filter.mp hg).2)
    bound (fun _ ok => gate_cover C size cap root sound _ ok)
  exact mid.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_le_univ _)))

theorem gate_lower (connected : G.Connects m) (size : Fintype.card R = 6*m)
    (cap : limit ≤ 4*m) (root : S) (ok : C.yes root = Models G.formula) :
    3^m ≤ Fintype.card S * 2^m := by
  have h := coverage C connected size cap root (fun _ a => ok ▸ a)
  have e : hits (fun x => C.yes root (encode (G.paint x))) = Fintype.card (R → Colour) := by
    simp [hits, ok, G.paint_models]
  rw [e, Nat.mul_comm] at h
  exact Nat.le_of_mul_le_mul_left h Fintype.card_pos

/-- All gate sets, Boolean leaf predicates and DAGs are quantified
after the choice of a single formula for the given size. -/
theorem exponential (hm : 0 < m) :
    ∃ f : Ends m, (draw f).Connects m ∧
      ∀ (S : Type) [Fintype S] (k : ℕ), k ≤ 4*m →
        ∀ (C : DAG (Vars (Roots m) (Bridges m)) S k) (root : S),
          C.yes root = Models (draw f).formula → 3^m ≤ Fintype.card S * 2^m := by
  obtain ⟨f, h⟩ := sparse hm
  exact ⟨f, h, fun _ _ _ cap C root => gate_lower C h (by simp [Roots]) cap root⟩

end Network
end Mettapedia.Combinatorics.WitnessRigidity.DynamicCover
