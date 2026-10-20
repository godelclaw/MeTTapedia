import MettapediaFourColor.WheelNeighborhood

/-!
# The complete joint boundary of a wheel at arbitrary hub degree

The actual hub rotation fixes its petals. At each petal, the first three
neighbours are the next petal, the hub, and the preceding petal. Every
remaining neighbour is either an owned exterior position or the final
position shared with the next petal. Facial triangles and chorded
four-cycles make all owned positions distinct and keep them outside the
core. The same argument applies at every hub degree at least five.

This is geometric recognition. It does not yet exclude extra edges between
distinct exterior positions or prove planarity of a contracted quotient.
-/

namespace FourColor.EvenWheelBoundaryReading

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap

noncomputable section

private def exteriorPositions (k : ℕ) :
    {p : Fin k // 3 ≤ p.val ∧ p.val + 1 < k} ≃ Fin (k - 4) where
  toFun p := ⟨p.val.val - 3, by have := p.property; omega⟩
  invFun p := ⟨⟨p.val + 3, by have := p.isLt; omega⟩,
    (show 3 ≤ p.val + 3 by omega), (show p.val + 3 + 1 < k by have := p.isLt; omega)⟩
  left_inv p := by
    apply Subtype.ext
    apply Fin.ext
    change p.val.val - 3 + 3 = p.val.val
    have := p.property
    omega
  right_inv p := by apply Fin.ext; change p.val + 3 - 3 = p.val; omega

variable {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
  (rotation : Data G) (d : G.Dart) {n : ℕ}
  (cyclic : rotation.IsVertexwiseCyclic) (degree : G.degree d.fst = n + 5)

abbrev Index (n : ℕ) := Fin (n + 5)

def petal (i : Index n) : V := WheelNeighborhood.neighbor rotation d i

omit [Finite V] [G.LocallyFinite] in
theorem petal_adjacent (i : Index n) : G.Adj d.fst (petal rotation d i) :=
  WheelNeighborhood.adjacent rotation d i

include cyclic degree in
theorem petal_injective : Function.Injective (petal rotation d : Index n → V) :=
  WheelNeighborhood.neighbor_injective rotation d cyclic degree (by omega)

omit [Finite V] [G.LocallyFinite] in
private theorem next_eq (i : Index n) :
    WheelNeighborhood.next (Nat.zero_lt_succ (n + 4)) i = i + 1 := by
  apply Fin.ext
  simp [WheelNeighborhood.next, Fin.val_add]

include cyclic degree in
theorem hub_corner (i : Index n) :
    Corner rotation d.fst (petal rotation d i) (petal rotation d (i + 1)) := by
  simpa only [petal, next_eq] using
    WheelNeighborhood.corner rotation d cyclic degree (by omega) i

variable (tri : Triangular rotation)

include cyclic degree tri

def base (i : Index n) : G.Dart :=
  ⟨(petal rotation d i, petal rotation d (i + 1)),
    (Corner.rotate rotation tri (hub_corner rotation d cyclic degree i)).1⟩

theorem first_turn (i : Index n) :
    rotation.vertexRotation (base rotation d cyclic degree tri i) =
      (⟨(petal rotation d i, d.fst), (petal_adjacent rotation d i).symm⟩ : G.Dart) :=
  (Corner.rotate rotation tri (hub_corner rotation d cyclic degree i)).2.2

theorem second_turn (i : Index n) :
    rotation.vertexRotation
      (⟨(petal rotation d i, d.fst), (petal_adjacent rotation d i).symm⟩ : G.Dart) =
      (⟨(petal rotation d i, petal rotation d (i - 1)),
        by simpa only [sub_add_cancel] using
          (Corner.rotate rotation tri (Corner.rotate rotation tri
            (hub_corner rotation d cyclic degree (i - 1)))).2.1⟩ : G.Dart) := by
  have hi : i - 1 + 1 = i := sub_add_cancel i 1
  simpa only [hi] using (Corner.rotate rotation tri (Corner.rotate rotation tri
    (hub_corner rotation d cyclic degree (i - 1)))).2.2

theorem around_one (i : Index n) :
    (WheelNeighborhood.around rotation (base rotation d cyclic degree tri i) 1).snd =
      d.fst := by
  simpa only [WheelNeighborhood.around, pow_one] using
    congrArg (fun e : G.Dart => e.snd) (first_turn rotation d cyclic degree tri i)

theorem around_two (i : Index n) :
    (WheelNeighborhood.around rotation (base rotation d cyclic degree tri i) 2).snd =
      petal rotation d (i - 1) := by
  simp only [WheelNeighborhood.around, pow_succ', pow_zero, Equiv.Perm.mul_apply,
    Equiv.Perm.one_apply, first_turn]
  have h := congrArg (fun e : G.Dart => e.snd) (second_turn rotation d cyclic degree tri i)
  exact h

/-- The final position and the next petal's first exterior position are
the same actual vertex, forced by triangular closure across their edge. -/
theorem last_seam (i : Index n) :
    (WheelNeighborhood.around rotation (base rotation d cyclic degree tri i)
      (G.degree (petal rotation d i) - 1)).snd =
      (WheelNeighborhood.around rotation (base rotation d cyclic degree tri (i + 1)) 3).snd := by
  have back : (base rotation d cyclic degree tri i).symm =
      WheelNeighborhood.around rotation (base rotation d cyclic degree tri (i + 1)) 2 := by
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · exact (WheelNeighborhood.around_fst rotation
        (base rotation d cyclic degree tri (i + 1)) 2).symm
    · have h := around_two rotation d cyclic degree tri (i + 1)
      change petal rotation d i = _
      simpa only [add_sub_cancel_right] using h.symm
  change ((rotation.vertexRotation ^
    (G.degree (base rotation d cyclic degree tri i).fst - 1))
    (base rotation d cyclic degree tri i)).snd = _
  rw [FacialStarCompletion.pow_pred rotation cyclic,
    FacialStarCompletion.across_edge rotation tri, back,
    WheelNeighborhood.around_step]

/-- Positions three through degree minus two own the exterior boundary.
The final position is shared with the next petal and is not owned twice. -/
abbrev Port := Σ i : Index n,
  {p : Fin (G.degree (petal rotation d i)) // 3 ≤ p.val ∧ p.val + 1 <
    G.degree (petal rotation d i)}

omit cyclic degree tri in
/-- The complete interface has one position per pentagonal petal and two
per hexagonal petal. This counts owned positions before any noncollision
theorem is used. -/
theorem port_card : Nat.card (Port rotation d (n := n)) =
    ∑ i : Index n, (G.degree (petal rotation d i) - 4) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  simpa using Fintype.card_congr (exteriorPositions (G.degree (petal rotation d i)))

def boundary (p : Port rotation d (n := n)) : V :=
  WheelNeighborhood.neighbor rotation (base rotation d cyclic degree tri p.1) p.2.val

theorem boundary_adjacent (p : Port rotation d (n := n)) :
    G.Adj (petal rotation d p.1) (boundary rotation d cyclic degree tri p) :=
  WheelNeighborhood.adjacent rotation (base rotation d cyclic degree tri p.1) p.2.val

/-- Every non-core neighbour occurs in this same boundary map. The final
star position is transported through the proved seam, not read afresh. -/
theorem covers_exterior
    (room : ∀ i : Index n, 5 ≤ G.degree (petal rotation d i))
    (i : Index n) {v : V} (adj : G.Adj (petal rotation d i) v)
    (not_hub : v ≠ d.fst) (not_petal : ∀ j : Index n, v ≠ petal rotation d j) :
    ∃ p : Port rotation d (n := n), boundary rotation d cyclic degree tri p = v := by
  obtain ⟨k, bound, eq⟩ := FacialStarCompletion.covers rotation cyclic
    (base rotation d cyclic degree tri i) (⟨(petal rotation d i, v), adj⟩ : G.Dart) rfl
  have value : (WheelNeighborhood.around rotation (base rotation d cyclic degree tri i) k).snd = v :=
    congrArg (fun e : G.Dart => e.snd) eq
  change k < G.degree (petal rotation d i) at bound
  have lower : 3 ≤ k := by
    by_contra hn
    interval_cases k
    · exact not_petal (i + 1) value.symm
    · exact not_hub (value.symm.trans (around_one rotation d cyclic degree tri i))
    · exact not_petal (i - 1) (value.symm.trans (around_two rotation d cyclic degree tri i))
  by_cases owned : k + 1 < G.degree (petal rotation d i)
  · exact ⟨⟨i, ⟨⟨k, bound⟩, lower, owned⟩⟩, value⟩
  · have last : k = G.degree (petal rotation d i) - 1 := by omega
    refine ⟨⟨i + 1, ⟨⟨3, by have := room (i + 1); omega⟩,
      (show 3 ≤ 3 by omega),
      (show 3 + 1 < G.degree (petal rotation d (i + 1)) by have := room (i + 1); omega)⟩⟩, ?_⟩
    change (WheelNeighborhood.around rotation (base rotation d cyclic degree tri (i + 1)) 3).snd = v
    rw [← last_seam rotation d cyclic degree tri i, ← last]
    exact value

theorem boundary_ne_hub (p : Port rotation d (n := n)) :
    boundary rotation d cyclic degree tri p ≠ d.fst := by
  intro eq
  have pos : 1 < G.degree (petal rotation d p.1) := by have := p.2.property; omega
  have values : WheelNeighborhood.neighbor rotation
      (base rotation d cyclic degree tri p.1) p.2.val =
      WheelNeighborhood.neighbor rotation (base rotation d cyclic degree tri p.1)
        (⟨1, pos⟩ : Fin (G.degree (petal rotation d p.1))) := by
    simpa only [boundary, WheelNeighborhood.neighbor, around_one] using eq
  have heq := WheelNeighborhood.neighbor_injective rotation
    (base rotation d cyclic degree tri p.1) cyclic rfl
    (show 0 < G.degree (petal rotation d p.1) by omega) values
  have := congrArg Fin.val heq
  change p.2.val.val = 1 at this
  have := p.2.property
  omega

variable (facial : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
  Corner rotation a b c ∨ Corner rotation a c b)

include facial

theorem petal_edge_iff (i j : Index n) :
    G.Adj (petal rotation d i) (petal rotation d j) ↔ j = i + 1 ∨ i = j + 1 := by
  simpa only [petal, next_eq] using
    WheelNeighborhood.rim_adj_iff rotation d tri cyclic degree (by omega) facial i j

/-- An owned outer position cannot capture any core vertex. -/
theorem boundary_ne_petal (p : Port rotation d (n := n)) (j : Index n) :
    boundary rotation d cyclic degree tri p ≠ petal rotation d j := by
  intro eq
  have adj := boundary_adjacent rotation d cyclic degree tri p
  rw [eq] at adj
  rcases (petal_edge_iff rotation d cyclic degree tri facial p.1 j).mp adj with h | h
  · have pos : 0 < G.degree (petal rotation d p.1) := by have := p.2.property; omega
    have same : WheelNeighborhood.neighbor rotation
        (base rotation d cyclic degree tri p.1) p.2.val =
        WheelNeighborhood.neighbor rotation (base rotation d cyclic degree tri p.1)
          (⟨0, pos⟩ : Fin (G.degree (petal rotation d p.1))) := by
      simpa only [boundary, h, WheelNeighborhood.neighbor, WheelNeighborhood.around, pow_zero,
        Equiv.Perm.one_apply, base] using eq
    have heq := WheelNeighborhood.neighbor_injective rotation
      (base rotation d cyclic degree tri p.1) cyclic rfl pos same
    have := congrArg Fin.val heq
    change p.2.val.val = 0 at this
    have := p.2.property
    omega
  · have prev : j = p.1 - 1 := by rw [h]; abel
    have pos : 2 < G.degree (petal rotation d p.1) := by have := p.2.property; omega
    have same : WheelNeighborhood.neighbor rotation
        (base rotation d cyclic degree tri p.1) p.2.val =
        WheelNeighborhood.neighbor rotation (base rotation d cyclic degree tri p.1)
          (⟨2, pos⟩ : Fin (G.degree (petal rotation d p.1))) := by
      simpa only [boundary, prev, WheelNeighborhood.neighbor, around_two] using eq
    have heq := WheelNeighborhood.neighbor_injective rotation
      (base rotation d cyclic degree tri p.1) cyclic rfl
      (show 0 < G.degree (petal rotation d p.1) by omega) same
    have := congrArg Fin.val heq
    change p.2.val.val = 2 at this
    have := p.2.property
    omega

theorem hub_not_adj_boundary (p : Port rotation d (n := n)) :
    ¬ G.Adj d.fst (boundary rotation d cyclic degree tri p) := by
  intro edge
  obtain ⟨j, hj⟩ := WheelNeighborhood.covers rotation d cyclic degree edge
  exact boundary_ne_petal rotation d cyclic degree tri facial p j hj.symm

/-- A facial triangle at the first petal edge would put an owned position
at position one or at the unowned final position. Both are excluded. -/
theorem next_not_adj_boundary (p : Port rotation d (n := n)) :
    ¬ G.Adj (petal rotation d (p.1 + 1)) (boundary rotation d cyclic degree tri p) := by
  intro edge
  let e := base rotation d cyclic degree tri p.1
  let q := p.2.val
  have pos : 0 < G.degree (petal rotation d p.1) := by have := p.2.property; omega
  rcases facial _ _ _ e.adj edge
      (boundary_adjacent rotation d cyclic degree tri p).symm with h | h
  · have step := (WheelNeighborhood.corner_iff rotation e cyclic rfl pos
      (⟨0, pos⟩ : Fin (G.degree (petal rotation d p.1))) q).mp h
    have eq := congrArg Fin.val step
    have small : 1 < G.degree (petal rotation d p.1) := by have := p.2.property; omega
    change p.2.val.val = 1 % G.degree (petal rotation d p.1) at eq
    rw [Nat.mod_eq_of_lt small] at eq
    have := p.2.property
    change p.2.val.val = 1 at eq
    omega
  · have step := (WheelNeighborhood.corner_iff rotation e cyclic rfl pos q
      (⟨0, pos⟩ : Fin (G.degree (petal rotation d p.1)))).mp h
    have eq := congrArg Fin.val step
    change 0 = (p.2.val.val + 1) % G.degree (petal rotation d p.1) at eq
    rw [Nat.mod_eq_of_lt p.2.property.2] at eq
    change 0 = p.2.val.val + 1 at eq
    omega

/-- One collision argument supplies the entire joint exterior interface.
There is no assumed injective port map and no selected colouring. -/
theorem boundary_injective
    (chord : ∀ a b c e, G.Adj a b → G.Adj b c → G.Adj c e → G.Adj e a →
      a ≠ c → b ≠ e → G.Adj a c ∨ G.Adj b e) :
    Function.Injective (boundary rotation d cyclic degree tri : Port rotation d (n := n) → V) := by
  intro p q eq
  by_cases same : p.1 = q.1
  · rcases p with ⟨i, s⟩
    rcases q with ⟨j, t⟩
    dsimp at same
    subst j
    have hi := WheelNeighborhood.neighbor_injective rotation
      (base rotation d cyclic degree tri i) cyclic rfl
      (show 0 < G.degree (petal rotation d i) by have := s.property; omega)
      (show WheelNeighborhood.neighbor rotation (base rotation d cyclic degree tri i) s.val =
        WheelNeighborhood.neighbor rotation (base rotation d cyclic degree tri i) t.val from eq)
    have st : s = t := Subtype.ext hi
    exact congrArg (Sigma.mk i) st
  · have cp := petal_adjacent rotation d p.1
    have cq := petal_adjacent rotation d q.1
    have aq : G.Adj (boundary rotation d cyclic degree tri p) (petal rotation d q.1) := by
      rw [eq]
      exact (boundary_adjacent rotation d cyclic degree tri q).symm
    rcases chord _ _ _ _ cp (boundary_adjacent rotation d cyclic degree tri p) aq cq.symm
        (boundary_ne_hub rotation d cyclic degree tri p).symm
        ((petal_injective rotation d cyclic degree).ne same) with h | h
    · exact (hub_not_adj_boundary rotation d cyclic degree tri facial p h).elim
    · rcases (petal_edge_iff rotation d cyclic degree tri facial p.1 q.1).mp h with h | h
      · have bad := boundary_adjacent rotation d cyclic degree tri q
        rw [← eq, h] at bad
        exact (next_not_adj_boundary rotation d cyclic degree tri facial p bad).elim
      · have bad := boundary_adjacent rotation d cyclic degree tri p
        rw [eq, h] at bad
        exact (next_not_adj_boundary rotation d cyclic degree tri facial q bad).elim

end
end FourColor.EvenWheelBoundaryReading
