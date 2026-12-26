import Mettapedia.Combinatorics.WitnessRigidity.ProfileBound

/-!
# Compatibility at a cut of a finite simple graph

The square or rectangular matrix uses all colour words on the two
sides. Within-side violations yield zero rows or columns. Adding any
number of isolated vertices on either side keeps the same rank bound
and preserves row distinctions.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Profile
open DynamicCover SpokeFit Finset Matrix Sum
open scoped Classical

variable {X Y V K : Type*}

noncomputable def table (K : Type*) [Field K] (R : X → Y → Prop) : Matrix X Y K :=
  Matrix.of fun x y => if R x y then 1 else 0

theorem fits_table (K : Type*) [Field K] (R : X → Y → Prop) :
    Fits R (table K R) := by
  intro x y
  simp [table]

theorem rank_columns [Fintype X] [Fintype Y] [Field K] (M : Matrix X Y K)
    (q : Y → Prop) (h : ∀ x y, M x y ≠ 0 → q y) : M.rank ≤ hits q := by
  rw [← rank_transpose]
  apply rank_le_card_of_support_subset
  rw [Function.support_subset_iff']
  intro y hn
  funext x
  by_contra e
  exact hn (mem_filter.mpr ⟨mem_univ _, h x y e⟩)

structure Graph where
  A : Type
  B : Type
  fa : Fintype A
  fb : Fintype B
  left : A → A → Prop
  right : B → B → Prop
  cross : A → B → Prop
  sl : Std.Symm left
  sr : Std.Symm right
  il : ∀ a, ¬left a a
  ir : ∀ b, ¬right b b

namespace Graph

instance (G : Graph) : Fintype G.A := G.fa
instance (G : Graph) : Fintype G.B := G.fb

def relation (G : Graph) := Cut (Proper G.left) (Proper G.right) G.cross

noncomputable def count (G : Graph) := distinct G.relation
noncomputable def cost (G : Graph) (K : Type*) [Field K] := (table K G.relation).rank

theorem upper (G : Graph) (K : Type*) [Field K] :
    G.count ≤ G.cost K * min (2^Fintype.card G.A) (3^Fintype.card G.B) :=
  cut_bound _ _ _ (fits_table K G.relation)

theorem positive (G : Graph) (K : Type*) [Field K] (h : 0 < G.count) : 0 < G.cost K := by
  by_contra! e
  have k := G.upper K
  rw [Nat.eq_zero_of_le_zero e, zero_mul] at k
  exact h.not_ge k

end Graph

variable {V : Type} [Fintype V] (E : V → V → Prop) (sym : Std.Symm E) (irr : ∀ v, ¬E v v)

def corona (a b : ℕ) : Graph where
  A := V ⊕ Fin a
  B := V ⊕ Fin b
  fa := inferInstance
  fb := inferInstance
  left _ _ := False
  right
    | inl v, inl w => E v w
    | _, _ => False
  cross
    | inl v, inl w => v = w
    | _, _ => False
  sl := ⟨fun _ _ h => h⟩
  sr := ⟨by rintro (v|i) (w|j) h <;> first | exact sym.symm _ _ h | exact h⟩
  il _ := id
  ir := by rintro (v|i); exact irr v; exact id

def trim {a : ℕ} (x : V ⊕ Fin a → Colour) (v : V) := x (inl v)

def pad (a : ℕ) (x : V → Colour) : V ⊕ Fin a → Colour
  | inl v => x v
  | inr _ => 0

theorem corona_row (a b : ℕ) (x : V ⊕ Fin a → Colour) (y : V ⊕ Fin b → Colour) :
    (corona E sym irr a b).relation x y ↔ Row E (trim x) (trim y) := by
  constructor
  · intro h
    exact ⟨fun v w e => h.2.1 (inl v) (inl w) e, fun v =>
      Ne.symm (h.2.2 (inl v) (inl v) rfl)⟩
  · rintro ⟨h, p⟩
    refine ⟨fun _ _ e => False.elim e, ?_, ?_⟩
    · rintro (v|i) (w|j) e <;> first | exact h v w e | exact False.elim e
    · rintro (v|i) (w|j) e <;> try exact False.elim e
      change v = w at e
      subst w
      exact Ne.symm (p v)

theorem corona_cost (a b : ℕ) (K : Type*) [Field K] :
    (corona E sym irr a b).cost K ≤ hits (Proper E) := by
  let M := table K (Row E)
  have eq : table K (corona E sym irr a b).relation =
      M.submatrix (trim (a := a)) (trim (a := b)) := by
    ext x y
    change (if (corona E sym irr a b).relation x y then (1:K) else 0) =
      (if Row E (trim (a := a) x) (trim (a := b) y) then 1 else 0)
    rw [propext (corona_row E sym irr a b x y)]
  unfold Graph.cost
  rw [eq]
  exact (rank_submatrix_le M _ _).trans (rank_columns M _ (fun x y h =>
    ((fits_table K (Row E) x y).mp h).1))

theorem corona_count [Nonempty V] (a b : ℕ) :
    hits (Full E) ≤ (corona E sym irr a b).count := by
  let G := corona E sym irr a b
  let f := fun x => G.relation (pad a x)
  apply card_le_card_of_injOn f
  · intro x hx
    apply mem_rows.mpr
    let v := Classical.arbitrary V
    obtain ⟨y, hy, _⟩ := (mem_filter.mp hx).2 v (shade (x v) true)
      ((shade_range _ _).mpr ⟨_, rfl⟩)
    exact ⟨pad a x, ⟨pad b y, (corona_row E sym irr a b _ _).mpr hy⟩, rfl⟩
  · intro x hx z _ e
    apply row_injective (mem_filter.mp hx).2
    intro y h
    have hz : G.relation (pad a z) (pad b y) := by
      rw [← show G.relation (pad a x) = G.relation (pad a z) from e]
      exact (corona_row E sym irr a b _ _).mpr h
    exact (corona_row E sym irr a b _ _).mp hz

end Mettapedia.Combinatorics.WitnessRigidity.Profile
