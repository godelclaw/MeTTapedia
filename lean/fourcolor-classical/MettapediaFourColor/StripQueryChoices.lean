import MettapediaFourColor.StripHighPortExample
import MettapediaFourColor.StripSourceDecision
import Mettapedia.GraphTheory.Kempe.ChainReadback

/-!
# A bounded obstruction to one-round and static complementary repairs

Every preparation of corners one and four in the high-port example is
retained. Proper partial transpositions are read from connected-chain root
choices. Exhausting those few choices proves that neither a single colour
pair nor two complementary pairs chosen in the same prepared input can
supply full source extension. The adaptive history in StripHighPortExample
uses the changed partition and succeeds. No global repair bound is claimed.
-/

namespace FourColor.StripQueryObstruction

open Color SimpleGraph StripHighPortExample
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- Preparation changes only the two independent degree-three corners. -/
def preparedValues (high : Bool) (v : Fin 31) : Color :=
  if v = 1 then (if high then c3 else c1) else state 0 v

theorem prepared_proper : ∀ p u v, exterior.Adj u v → preparedValues p u ≠ preparedValues p v := by decide +kernel
def prepared (p : Bool) : exterior.Coloring Color := .mk (preparedValues p) (fun h => prepared_proper p _ _ h)

/-- Six individual pairs and the three complementary pair matchings. -/
def scheme : Fin 9 → Color → Color := ![
  Equiv.swap c0 c1,
  Equiv.swap c0 c2,
  Equiv.swap c0 c3,
  Equiv.swap c1 c2,
  Equiv.swap c1 c3,
  Equiv.swap c2 c3,
  (fun c => Equiv.swap c2 c3 (Equiv.swap c0 c1 c)),
  (fun c => Equiv.swap c1 c3 (Equiv.swap c0 c2 c)),
  (fun c => Equiv.swap c1 c2 (Equiv.swap c0 c3 c))]

def observed : List (Fin 31) := [0,2,3,5,6,7,8,9,10,15,24]

def chainLists : Bool → Fin 9 → List (List (Fin 31))
  | false,0 => [[0,1,2,29,14,20,14,29,2,1,0],[4,5,21,5,4],[7,11,23,11,27,17,27,11,7]]
  | false,1 => [[0,10,23,8,7,6,5,6,7,8,23,10,0,15,2,3,14,22,14,3,2,15,25,13,25,15,0]]
  | false,2 => [[0,18,25,12,2,12,25,18,0],[5,24,14,19,14,24,5],[7,30,27,16,23,9,23,16,27,30,7]]
  | false,3 => [[1,15,1],[3,4,3,29,22,26,13,20,28,17,10,17,28,21,6,21,28,20,13,26,22,29,3],[8,11,8]]
  | false,4 => [[4,24,20,18,17,16,11,30,21,30,11,16,17,18,20,19,26,12,29,12,26,19,20,24,4],[9]]
  | false,5 => [[3,24,28,18,10,9,8,9,10,16,10,18,13,19,22,12,15,12,22,19,13,18,28,30,6,30,28,24,3]]
  | false,6 => [[0,1,2,29,14,20,14,29,2,1,0],[4,5,21,5,4],[7,11,23,11,27,17,27,11,7],[3,24,28,18,10,9,8,9,10,16,10,18,13,19,22,12,15,12,22,19,13,18,28,30,6,30,28,24,3]]
  | false,7 => [[0,10,23,8,7,6,5,6,7,8,23,10,0,15,2,3,14,22,14,3,2,15,25,13,25,15,0],[4,24,20,18,17,16,11,30,21,30,11,16,17,18,20,19,26,12,29,12,26,19,20,24,4],[9]]
  | false,8 => [[0,18,25,12,2,12,25,18,0],[5,24,14,19,14,24,5],[7,30,27,16,23,9,23,16,27,30,7],[1,15,1],[3,4,3,29,22,26,13,20,28,17,10,17,28,21,6,21,28,20,13,26,22,29,3],[8,11,8]]
  | true,0 => [[0],[2,29,14,20,14,29,2],[4,5,21,5,4],[7,11,23,11,27,17,27,11,7]]
  | true,1 => [[0,10,23,8,7,6,5,6,7,8,23,10,0,15,2,3,14,22,14,3,2,15,25,13,25,15,0]]
  | true,2 => [[0,1,2,12,25,18,25,12,2,1,0],[5,24,14,19,14,24,5],[7,30,27,16,23,9,23,16,27,30,7]]
  | true,3 => [[3,4,3,29,22,26,13,20,28,17,10,17,28,21,6,21,28,20,13,26,22,29,3],[8,11,8],[15]]
  | true,4 => [[4,24,20,18,17,16,11,30,21,30,11,16,17,18,20,19,26,12,29,12,26,19,20,24,4],[9]]
  | true,5 => [[1,15,12,22,19,13,18,10,9,8,9,10,16,10,18,28,24,3,24,28,30,6,30,28,18,13,19,22,12,15,1]]
  | true,6 => [[0],[2,29,14,20,14,29,2],[4,5,21,5,4],[7,11,23,11,27,17,27,11,7],[1,15,12,22,19,13,18,10,9,8,9,10,16,10,18,28,24,3,24,28,30,6,30,28,18,13,19,22,12,15,1]]
  | true,7 => [[0,10,23,8,7,6,5,6,7,8,23,10,0,15,2,3,14,22,14,3,2,15,25,13,25,15,0],[4,24,20,18,17,16,11,30,21,30,11,16,17,18,20,19,26,12,29,12,26,19,20,24,4],[9]]
  | true,8 => [[0,1,2,12,25,18,25,12,2,1,0],[5,24,14,19,14,24,5],[7,30,27,16,23,9,23,16,27,30,7],[3,4,3,29,22,26,13,20,28,17,10,17,28,21,6,21,28,20,13,26,22,29,3],[8,11,8],[15]]

abbrev width : Fin 9 → ℕ := ![4,1,3,3,2,1,5,3,6]

def chain (p : Bool) (m : Fin 9) (k : Fin 6) : List (Fin 31) :=
  let lists := chainLists p m
  (lists[k.val]?).getD []
def root (p : Bool) (m : Fin 9) (k : Fin 6) := (chain p m k).headD 0

def label (p : Bool) (m : Fin 9) (v : Fin 31) : Fin 6 :=
  if v ∈ chain p m 0 then 0 else
  if v ∈ chain p m 1 then 1 else
  if v ∈ chain p m 2 then 2 else
  if v ∈ chain p m 3 then 3 else
  if v ∈ chain p m 4 then 4 else 5

theorem chains_checked : ∀ p m k,
    (chain p m k).IsChain exterior.Adj ∧
    (∀ v ∈ chain p m k, prepared p v = prepared p (root p m k) ∨
      prepared p v = scheme m (prepared p (root p m k))) ∧
    (∀ v ∈ chain p m k, scheme m (prepared p v) =
      Equiv.swap (prepared p (root p m k)) (scheme m (prepared p (root p m k))) (prepared p v)) := by
  decide +kernel

theorem covers_checked : ∀ p m v, v ∈ observed → scheme m (prepared p v) ≠ prepared p v →
    v ∈ chain p m (label p m v) ∧ root p m (label p m v) ∈ chain p m (label p m v) := by
  decide +kernel

def queryValues (p : Bool) (m : Fin 9) (bits : Fin 6 → Bool) (v : Fin 31) : Color :=
  if bits (label p m v) = true then prepared p v else scheme m (prepared p v)

/-- Proper endpoints cannot choose different swap decisions along an active
chain. Root observations cover every possible physical batch endpoint. -/
theorem readback (p : Bool) (m : Fin 9) (D : exterior.Coloring Color)
    (hpair : ∀ v, D v = prepared p v ∨ D v = scheme m (prepared p v)) :
    ∃ bits : Fin 6 → Bool, ∀ v ∈ observed, D v = queryValues p m bits v := by
  let bits : Fin 6 → Bool := fun k => decide (D (root p m k) = prepared p (root p m k))
  refine ⟨bits,fun v seen => ?_⟩
  by_cases active : scheme m (prepared p v) = prepared p v
  · have same : D v = prepared p v := by simpa only [active,or_self] using hpair v
    simp only [queryValues,active,ite_self]
    exact same
  · let k := label p m v
    obtain ⟨hv,hr⟩ := covers_checked p m v seen active
    obtain ⟨connected,ha,hs⟩ := chains_checked p m k
    have localPair : ∀ x ∈ chain p m k,
        D x = prepared p x ∨ D x =
          Equiv.swap (prepared p (root p m k)) (scheme m (prepared p (root p m k))) (prepared p x) :=
      fun x hx => (hpair x).imp_right (fun h => h.trans (hs x hx))
    have value := Coloring.read_on_active_chain (prepared p) D
      (prepared p (root p m k)) (scheme m (prepared p (root p m k)))
      (chain p m k) connected ha localPair hr hv
    rw [← hs v hv] at value
    simpa only [queryValues,bits,decide_eq_true_eq] using value

def admissible (q : Fin 31 → Color) (x y : Color) : Prop :=
  x ≠ q 0 ∧ x ≠ q 2 ∧ x ≠ q 15 ∧ y ≠ q 3 ∧ y ≠ q 5 ∧ y ≠ q 24
instance (q : Fin 31 → Color) (x y : Color) : Decidable (admissible q x y) := by unfold admissible; infer_instance

def endBoundary (q : Fin 31 → Color) (x y : Color) (i : Fin 11) : Color :=
  if i = 1 then x else if i = 4 then y else q (port i)

theorem label_bound : ∀ p m v, v ∈ observed → scheme m (prepared p v) ≠ prepared p v →
    (label p m v).val < width m := by decide +kernel

def compactBits (m : Fin 9) (bits : Fin (width m) → Bool) (k : Fin 6) : Bool :=
  if h : k.val < width m then bits ⟨k.val,h⟩ else false

theorem compact_readback (p : Bool) (m : Fin 9) (D : exterior.Coloring Color)
    (hpair : ∀ v, D v = prepared p v ∨ D v = scheme m (prepared p v)) :
    ∃ bits : Fin (width m) → Bool, ∀ v ∈ observed,
      D v = queryValues p m (compactBits m bits) v := by
  obtain ⟨bits,reading⟩ := readback p m D hpair
  have bound : ∀ m, width m ≤ 6 := by decide +kernel
  let small : Fin (width m) → Bool := fun k => bits ⟨k.val,lt_of_lt_of_le k.isLt (bound m)⟩
  refine ⟨small,fun v seen => ?_⟩
  rw [reading v seen]
  by_cases fixed : scheme m (prepared p v) = prepared p v
  · simp only [queryValues,fixed,ite_self]
  · have h := label_bound p m v seen fixed
    simp only [queryValues,compactBits,dite_eq_left h,small]

-- Boolean root coordinates avoid enumeration of a function space.
theorem blocked_bits_0 : ∀ p b0 b1 b2 b3 x y,
    admissible (queryValues p 0 ![b0,b1,b2,b3,false,false]) x y →
      StripSourceDecision.accepts (endBoundary (queryValues p 0 ![b0,b1,b2,b3,false,false]) x y) = false := by
  decide +kernel

theorem blocked_bits_1 : ∀ p b0 x y,
    admissible (queryValues p 1 ![b0,false,false,false,false,false]) x y →
      StripSourceDecision.accepts (endBoundary (queryValues p 1 ![b0,false,false,false,false,false]) x y) = false := by
  decide +kernel

theorem blocked_bits_2 : ∀ p b0 b1 b2 x y,
    admissible (queryValues p 2 ![b0,b1,b2,false,false,false]) x y →
      StripSourceDecision.accepts (endBoundary (queryValues p 2 ![b0,b1,b2,false,false,false]) x y) = false := by
  decide +kernel

theorem blocked_bits_3 : ∀ p b0 b1 b2 x y,
    admissible (queryValues p 3 ![b0,b1,b2,false,false,false]) x y →
      StripSourceDecision.accepts (endBoundary (queryValues p 3 ![b0,b1,b2,false,false,false]) x y) = false := by
  decide +kernel

theorem blocked_bits_4 : ∀ p b0 b1 x y,
    admissible (queryValues p 4 ![b0,b1,false,false,false,false]) x y →
      StripSourceDecision.accepts (endBoundary (queryValues p 4 ![b0,b1,false,false,false,false]) x y) = false := by
  decide +kernel

theorem blocked_bits_5 : ∀ p b0 x y,
    admissible (queryValues p 5 ![b0,false,false,false,false,false]) x y →
      StripSourceDecision.accepts (endBoundary (queryValues p 5 ![b0,false,false,false,false,false]) x y) = false := by
  decide +kernel

theorem blocked_bits_6 : ∀ p b0 b1 b2 b3 b4 x y,
    admissible (queryValues p 6 ![b0,b1,b2,b3,b4,false]) x y →
      StripSourceDecision.accepts (endBoundary (queryValues p 6 ![b0,b1,b2,b3,b4,false]) x y) = false := by
  decide +kernel

theorem blocked_bits_7 : ∀ p b0 b1 b2 x y,
    admissible (queryValues p 7 ![b0,b1,b2,false,false,false]) x y →
      StripSourceDecision.accepts (endBoundary (queryValues p 7 ![b0,b1,b2,false,false,false]) x y) = false := by
  decide +kernel

theorem blocked_bits_8 : ∀ p b0 b1 b2 b3 b4 b5 x y,
    admissible (queryValues p 8 ![b0,b1,b2,b3,b4,b5]) x y →
      StripSourceDecision.accepts (endBoundary (queryValues p 8 ![b0,b1,b2,b3,b4,b5]) x y) = false := by
  decide +kernel

theorem blocked_checked : ∀ p m (bits : Fin (width m) → Bool) x y,
    admissible (queryValues p m (compactBits m bits)) x y →
      StripSourceDecision.accepts (endBoundary (queryValues p m (compactBits m bits)) x y) = false := by
  intro p m
  fin_cases m
  · change ∀ (bits : Fin 4 → Bool) x y,
      admissible (queryValues p 0 (compactBits 0 bits)) x y →
        StripSourceDecision.accepts (endBoundary (queryValues p 0 (compactBits 0 bits)) x y) = false
    intro bits x y guard
    have same : compactBits 0 bits = ![bits 0,bits 1,bits 2,bits 3,false,false] := by
      ext k
      fin_cases k <;> rfl
    rw [same] at guard ⊢
    exact blocked_bits_0 p (bits 0) (bits 1) (bits 2) (bits 3) x y guard
  · change ∀ (bits : Fin 1 → Bool) x y,
      admissible (queryValues p 1 (compactBits 1 bits)) x y →
        StripSourceDecision.accepts (endBoundary (queryValues p 1 (compactBits 1 bits)) x y) = false
    intro bits x y guard
    have same : compactBits 1 bits = ![bits 0,false,false,false,false,false] := by
      ext k
      fin_cases k <;> rfl
    rw [same] at guard ⊢
    exact blocked_bits_1 p (bits 0) x y guard
  · change ∀ (bits : Fin 3 → Bool) x y,
      admissible (queryValues p 2 (compactBits 2 bits)) x y →
        StripSourceDecision.accepts (endBoundary (queryValues p 2 (compactBits 2 bits)) x y) = false
    intro bits x y guard
    have same : compactBits 2 bits = ![bits 0,bits 1,bits 2,false,false,false] := by
      ext k
      fin_cases k <;> rfl
    rw [same] at guard ⊢
    exact blocked_bits_2 p (bits 0) (bits 1) (bits 2) x y guard
  · change ∀ (bits : Fin 3 → Bool) x y,
      admissible (queryValues p 3 (compactBits 3 bits)) x y →
        StripSourceDecision.accepts (endBoundary (queryValues p 3 (compactBits 3 bits)) x y) = false
    intro bits x y guard
    have same : compactBits 3 bits = ![bits 0,bits 1,bits 2,false,false,false] := by
      ext k
      fin_cases k <;> rfl
    rw [same] at guard ⊢
    exact blocked_bits_3 p (bits 0) (bits 1) (bits 2) x y guard
  · change ∀ (bits : Fin 2 → Bool) x y,
      admissible (queryValues p 4 (compactBits 4 bits)) x y →
        StripSourceDecision.accepts (endBoundary (queryValues p 4 (compactBits 4 bits)) x y) = false
    intro bits x y guard
    have same : compactBits 4 bits = ![bits 0,bits 1,false,false,false,false] := by
      ext k
      fin_cases k <;> rfl
    rw [same] at guard ⊢
    exact blocked_bits_4 p (bits 0) (bits 1) x y guard
  · change ∀ (bits : Fin 1 → Bool) x y,
      admissible (queryValues p 5 (compactBits 5 bits)) x y →
        StripSourceDecision.accepts (endBoundary (queryValues p 5 (compactBits 5 bits)) x y) = false
    intro bits x y guard
    have same : compactBits 5 bits = ![bits 0,false,false,false,false,false] := by
      ext k
      fin_cases k <;> rfl
    rw [same] at guard ⊢
    exact blocked_bits_5 p (bits 0) x y guard
  · change ∀ (bits : Fin 5 → Bool) x y,
      admissible (queryValues p 6 (compactBits 6 bits)) x y →
        StripSourceDecision.accepts (endBoundary (queryValues p 6 (compactBits 6 bits)) x y) = false
    intro bits x y guard
    have same : compactBits 6 bits = ![bits 0,bits 1,bits 2,bits 3,bits 4,false] := by
      ext k
      fin_cases k <;> rfl
    rw [same] at guard ⊢
    exact blocked_bits_6 p (bits 0) (bits 1) (bits 2) (bits 3) (bits 4) x y guard
  · change ∀ (bits : Fin 3 → Bool) x y,
      admissible (queryValues p 7 (compactBits 7 bits)) x y →
        StripSourceDecision.accepts (endBoundary (queryValues p 7 (compactBits 7 bits)) x y) = false
    intro bits x y guard
    have same : compactBits 7 bits = ![bits 0,bits 1,bits 2,false,false,false] := by
      ext k
      fin_cases k <;> rfl
    rw [same] at guard ⊢
    exact blocked_bits_7 p (bits 0) (bits 1) (bits 2) x y guard
  · change ∀ (bits : Fin 6 → Bool) x y,
      admissible (queryValues p 8 (compactBits 8 bits)) x y →
        StripSourceDecision.accepts (endBoundary (queryValues p 8 (compactBits 8 bits)) x y) = false
    intro bits x y guard
    have same : compactBits 8 bits = ![bits 0,bits 1,bits 2,bits 3,bits 4,bits 5] := by
      ext k
      fin_cases k <;> rfl
    rw [same] at guard ⊢
    exact blocked_bits_8 p (bits 0) (bits 1) (bits 2) (bits 3) (bits 4) (bits 5) x y guard

end FourColor.StripQueryObstruction
