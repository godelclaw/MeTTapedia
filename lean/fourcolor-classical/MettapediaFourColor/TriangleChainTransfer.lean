import MettapediaFourColor.BoundaryEarRepair

/-!
# Joint, costed transfer through a triangle chain

The twelve ordered pairs of distinct colours are the states. Each triangle
retains one endpoint and inserts one fresh vertex. A transfer carries both
endpoint pairs and one complete colouring witness; costs count violated
vertex lists, truncated at two. Two cap vertices are then reconstructed from
that same witness.

The turn list is stored from newest to oldest. The chain length and turns
are unrestricted. This is the interpretation of
the transfer relation, not a D-reducibility or Kempe-selection theorem.
-/

namespace FourColor.TriangleChainTransfer

open Color

abbrev Pair := {p : Color × Color // p.1 ≠ p.2}

theorem pair_count : Fintype.card Pair = 12 := by decide +kernel

/-- `true` retains the first frontier vertex; `false` retains the second. -/
abbrev Vertex : List Bool → Type
  | [] => Fin 2
  | _ :: turns => Option (Vertex turns)

def frontier : (turns : List Bool) → Fin 2 → Vertex turns
  | [], i => i
  | left :: turns, i =>
      if left then if i = 0 then some (frontier turns 0) else none
      else if i = 0 then none else some (frontier turns 1)

def origin : (turns : List Bool) → Fin 2 → Vertex turns
  | [], i => i
  | _ :: turns, i => some (origin turns i)

def graph : (turns : List Bool) → SimpleGraph (Vertex turns)
  | [] => ⊤
  | _ :: turns => BoundaryEarRepair.ear (graph turns)
      (frontier turns 0) (frontier turns 1)

theorem origin_edge (turns : List Bool) :
    (graph turns).Adj (origin turns 0) (origin turns 1) := by
  induction turns with
  | nil => change (0 : Fin 2) ≠ 1; decide
  | cons left turns ih => exact ih

theorem frontier_edge (turns : List Bool) :
    (graph turns).Adj (frontier turns 0) (frontier turns 1) := by
  cases turns with
  | nil => change (0 : Fin 2) ≠ 1; decide
  | cons left turns =>
      cases left <;> simp [frontier, graph, BoundaryEarRepair.ear]

def penalty (allowed : Finset Color) (c : Color) : ℕ :=
  if c ∈ allowed then 0 else 1

def cost : (turns : List Bool) → (Vertex turns → Finset Color) →
    (Vertex turns → Color) → ℕ
  | [], allowed, c => min 2 (penalty (allowed 0) (c 0) + penalty (allowed 1) (c 1))
  | _ :: turns, allowed, c =>
      min 2 (cost turns (fun v => allowed (some v)) (fun v => c (some v)) +
        penalty (allowed none) (c none))

theorem cost_le_two (turns : List Bool) (allowed : Vertex turns → Finset Color)
    (c : Vertex turns → Color) : cost turns allowed c ≤ 2 := by
  cases turns <;> exact Nat.min_le_left _ _

private theorem min_two_zero (n : ℕ) : min 2 n = 0 ↔ n = 0 := by omega

theorem cost_zero (turns : List Bool) (allowed : Vertex turns → Finset Color)
    (c : Vertex turns → Color) : cost turns allowed c = 0 ↔ ∀ v, c v ∈ allowed v := by
  induction turns with
  | nil =>
      change min 2 (penalty (allowed 0) (c 0) + penalty (allowed 1) (c 1)) = 0 ↔ _
      rw [min_two_zero, Nat.add_eq_zero_iff]
      simp [penalty, Fin.forall_fin_two]
  | cons left turns ih =>
      simp only [cost, min_two_zero, Nat.add_eq_zero_iff]
      rw [ih]
      simp [penalty, Option.forall, and_comm]

def advance (left : Bool) (p : Color × Color) (fresh : Color) : Color × Color :=
  if left then (p.1, fresh) else (fresh, p.2)

/-- Relational composition keeps the same whole intermediate pair. -/
def Transfer : (turns : List Bool) → (Vertex turns → Finset Color) →
    Pair → Pair → ℕ → Prop
  | [], allowed, a, b, n =>
      b = a ∧ n = min 2 (penalty (allowed 0) a.val.1 + penalty (allowed 1) a.val.2)
  | left :: turns, allowed, a, b, n =>
      ∃ middle : Pair, ∃ oldCost : Fin 3, ∃ fresh : Color,
        Transfer turns (fun v => allowed (some v)) a middle oldCost.val ∧
        fresh ≠ middle.val.1 ∧ fresh ≠ middle.val.2 ∧
        b.val = advance left middle.val fresh ∧
        n = min 2 (oldCost.val + penalty (allowed none) fresh)

instance transferDecidable : (turns : List Bool) →
    (allowed : Vertex turns → Finset Color) → (a b : Pair) → (n : ℕ) →
    Decidable (Transfer turns allowed a b n)
  | [], allowed, a, b, n => by unfold Transfer; infer_instance
  | _ :: turns, allowed, a, b, n => by
      letI (middle : Pair) (oldCost : Fin 3) :
          Decidable (Transfer turns (fun v => allowed (some v)) a middle oldCost.val) :=
        transferDecidable turns _ a middle oldCost.val
      unfold Transfer
      infer_instance

/-- The transfer reconstructs an actual colouring of every edge of the chain.
Both observed pairs are read from that one colouring. -/
theorem transfer_iff (turns : List Bool) (allowed : Vertex turns → Finset Color)
    (a b : Pair) (n : ℕ) : Transfer turns allowed a b n ↔
      ∃ c : (graph turns).Coloring Color,
        (c (origin turns 0), c (origin turns 1)) = a.val ∧
        (c (frontier turns 0), c (frontier turns 1)) = b.val ∧
        cost turns allowed c = n := by
  induction turns generalizing a b n with
  | nil =>
      constructor
      · rintro ⟨hab, hn⟩
        subst b
        subst n
        let c : (graph []).Coloring Color := .mk (fun i => if i = 0 then a.val.1 else a.val.2)
          (by
            intro i j h
            fin_cases i <;> fin_cases j <;>
              simp_all [graph, SimpleGraph.top_adj, a.property, ne_comm])
        have c0 : c 0 = a.val.1 := rfl
        have c1 : c 1 = a.val.2 := rfl
        refine ⟨c, ?_, ?_, ?_⟩
        · change (c 0, c 1) = a.val
          rw [c0, c1]
        · change (c 0, c 1) = a.val
          rw [c0, c1]
        · change min 2 (penalty (allowed 0) (c 0) + penalty (allowed 1) (c 1)) = _
          rw [c0, c1]
      · rintro ⟨c, ha, hb, hn⟩
        have eq : b = a := Subtype.ext (hb.symm.trans ha)
        refine ⟨eq, ?_⟩
        have h0 : c 0 = a.val.1 := congrArg Prod.fst ha
        have h1 : c 1 = a.val.2 := congrArg Prod.snd ha
        change min 2 (penalty (allowed 0) (c 0) + penalty (allowed 1) (c 1)) = n at hn
        rw [h0, h1] at hn
        exact hn.symm
  | cons left turns ih =>
      constructor
      · rintro ⟨middle, oldCost, fresh, old, h0, h1, hb, hn⟩
        obtain ⟨c, ha, hm, hc⟩ := (ih _ _ _ _).mp old
        have cm0 : c (frontier turns 0) = middle.val.1 := congrArg Prod.fst hm
        have cm1 : c (frontier turns 1) = middle.val.2 := congrArg Prod.snd hm
        let full := BoundaryEarRepair.extend (u := frontier turns 0) (v := frontier turns 1) c fresh
          (by simpa only [cm0] using h0) (by simpa only [cm1] using h1)
        refine ⟨full, ha, ?_, ?_⟩
        · cases left
          · change (fresh, c (frontier turns 1)) = b.val
            rw [cm1]
            exact hb.symm
          · change (c (frontier turns 0), fresh) = b.val
            rw [cm0]
            exact hb.symm
        · change min 2 (cost turns (fun v => allowed (some v)) c +
            penalty (allowed none) fresh) = n
          rw [hc, hn]
      · rintro ⟨full, ha, hb, hn⟩
        let c := BoundaryEarRepair.restrict full
        let middle : Pair := ⟨(c (frontier turns 0), c (frontier turns 1)),
          c.valid (frontier_edge turns)⟩
        refine ⟨middle, ⟨cost turns (fun v => allowed (some v)) c,
            Nat.lt_succ_iff.mpr (cost_le_two _ _ _)⟩, full none,
          (ih _ _ _ _).mpr ⟨c, ha, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
        · exact full.valid (show (graph (left :: turns)).Adj none
            (some (frontier turns 0)) from Or.inl rfl)
        · exact full.valid (show (graph (left :: turns)).Adj none
            (some (frontier turns 1)) from Or.inr rfl)
        · change b.val = advance left
            (full (some (frontier turns 0)), full (some (frontier turns 1))) (full none)
          cases left <;> simpa [frontier, advance] using hb.symm
        · exact hn.symm

/-- Zero cost means a complete, compatible list-colouring witness. -/
theorem transfer_zero_iff (turns : List Bool) (allowed : Vertex turns → Finset Color)
    (a b : Pair) : Transfer turns allowed a b 0 ↔
      ∃ c : (graph turns).Coloring Color,
        (c (origin turns 0), c (origin turns 1)) = a.val ∧
        (c (frontier turns 0), c (frontier turns 1)) = b.val ∧
        ∀ v, c v ∈ allowed v := by
  rw [transfer_iff]
  exact exists_congr fun c => and_congr_right fun _ => and_congr_right fun _ =>
    cost_zero turns allowed c

/-- An executable twelve-by-twelve matrix. The value two also includes
unreachable endpoint pairs; zero and one retain their exact witness meaning. -/
def matrix (turns : List Bool) (allowed : Vertex turns → Finset Color)
    (a b : Pair) : Fin 3 :=
  if Transfer turns allowed a b 0 then 0
  else if Transfer turns allowed a b 1 then 1 else 2

theorem matrix_zero (turns : List Bool) (allowed : Vertex turns → Finset Color)
    (a b : Pair) : matrix turns allowed a b = 0 ↔ Transfer turns allowed a b 0 := by
  by_cases h0 : Transfer turns allowed a b 0 <;>
    by_cases h1 : Transfer turns allowed a b 1 <;> simp [matrix, h0, h1]

theorem matrix_one (turns : List Bool) (allowed : Vertex turns → Finset Color)
    (a b : Pair) : matrix turns allowed a b = 1 ↔
      ¬ Transfer turns allowed a b 0 ∧ Transfer turns allowed a b 1 := by
  by_cases h0 : Transfer turns allowed a b 0 <;>
    by_cases h1 : Transfer turns allowed a b 1 <;> simp [matrix, h0, h1]

theorem matrix_zero_witness (turns : List Bool) (allowed : Vertex turns → Finset Color)
    (a b : Pair) (zero : matrix turns allowed a b = 0) :
      ∃ c : (graph turns).Coloring Color,
        (c (origin turns 0), c (origin turns 1)) = a.val ∧
        (c (frontier turns 0), c (frontier turns 1)) = b.val ∧
        ∀ v, c v ∈ allowed v :=
  (transfer_zero_iff _ _ _ _).mp ((matrix_zero _ _ _ _).mp zero)

theorem matrix_one_witness (turns : List Bool) (allowed : Vertex turns → Finset Color)
    (a b : Pair) (one : matrix turns allowed a b = 1) :
      ∃ c : (graph turns).Coloring Color,
        (c (origin turns 0), c (origin turns 1)) = a.val ∧
        (c (frontier turns 0), c (frontier turns 1)) = b.val ∧
        cost turns allowed c = 1 :=
  (transfer_iff _ _ _ _ _).mp ((matrix_one _ _ _ _).mp one).2

/-- The two cap vertices are distinct additions to the same middle graph. -/
def capped (turns : List Bool) : SimpleGraph (Option (Option (Vertex turns))) :=
  BoundaryEarRepair.ear
    (BoundaryEarRepair.ear (graph turns) (origin turns 0) (origin turns 1))
    (some (frontier turns 0)) (some (frontier turns 1))

/-- The chosen cap colours and the middle use one common transfer witness. -/
theorem reconstruct_caps (turns : List Bool)
    (allowed : Option (Option (Vertex turns)) → Finset Color) (a b : Pair)
    (transfer : Transfer turns (fun v => allowed (some (some v))) a b 0)
    (first last : Color) (first_allowed : first ∈ allowed (some none))
    (last_allowed : last ∈ allowed none)
    (first0 : first ≠ a.val.1) (first1 : first ≠ a.val.2)
    (last0 : last ≠ b.val.1) (last1 : last ≠ b.val.2) :
    ∃ c : (capped turns).Coloring Color,
      c (some none) = first ∧ c none = last ∧ ∀ v, c v ∈ allowed v := by
  obtain ⟨middle, ha, hb, valid⟩ := (transfer_zero_iff _ _ _ _).mp transfer
  have ma0 : middle (origin turns 0) = a.val.1 := congrArg Prod.fst ha
  have ma1 : middle (origin turns 1) = a.val.2 := congrArg Prod.snd ha
  have mb0 : middle (frontier turns 0) = b.val.1 := congrArg Prod.fst hb
  have mb1 : middle (frontier turns 1) = b.val.2 := congrArg Prod.snd hb
  let left := BoundaryEarRepair.extend (u := origin turns 0) (v := origin turns 1) middle first
    (by simpa only [ma0] using first0) (by simpa only [ma1] using first1)
  let full := BoundaryEarRepair.extend (u := some (frontier turns 0))
    (v := some (frontier turns 1)) left last
    (by change last ≠ middle (frontier turns 0); rw [mb0]; exact last0)
    (by change last ≠ middle (frontier turns 1); rw [mb1]; exact last1)
  refine ⟨full, rfl, rfl, ?_⟩
  rintro (_ | (_ | v))
  · exact last_allowed
  · exact first_allowed
  · exact valid v

/-- Both cap choices are checked against the same executable matrix entry. -/
theorem matrix_reconstruct_caps (turns : List Bool)
    (allowed : Option (Option (Vertex turns)) → Finset Color) (a b : Pair)
    (zero : matrix turns (fun v => allowed (some (some v))) a b = 0)
    (first last : Color) (first_allowed : first ∈ allowed (some none))
    (last_allowed : last ∈ allowed none)
    (first0 : first ≠ a.val.1) (first1 : first ≠ a.val.2)
    (last0 : last ≠ b.val.1) (last1 : last ≠ b.val.2) :
    ∃ c : (capped turns).Coloring Color,
      c (some none) = first ∧ c none = last ∧ ∀ v, c v ∈ allowed v :=
  reconstruct_caps turns allowed a b ((matrix_zero _ _ _ _).mp zero)
    first last first_allowed last_allowed first0 first1 last0 last1

end FourColor.TriangleChainTransfer
