import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic

/-!
# Complete colouring reconstruction at an even star

The parity argument in the Golovina--Yaglom fold is about a single
colouring of the whole smaller graph. A path of neighbours of one vertex
uses two colours and alternates. An even such path makes its endpoints
equal, providing the shared choice needed to restore a four-valent star.

These are colouring laws. The geometric construction of the smaller map
and the supply of its even neighbour path are separate obligations.
-/

namespace FourColor.EulerianStarColouring

abbrev Palette := Fin 3

private theorem third_exists : ∀ a b : Palette, ∃ c : Palette, c ≠ a ∧ c ≠ b := by
  decide +kernel

private theorem two_steps : ∀ a x y z : Palette,
    x ≠ a → y ≠ a → z ≠ a → x ≠ y → y ≠ z → x = z := by
  decide +kernel

/-- Alternation is uniform in path length; there is no per-length table. -/
theorem even_path (c : ℕ → Palette) (a : Palette) (k : ℕ)
    (avoid : ∀ i, i ≤ 2 * k → c i ≠ a)
    (proper : ∀ i, i < 2 * k → c i ≠ c (i + 1)) : c 0 = c (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prefix_eq := ih (fun i hi => avoid i (by omega))
      (fun i hi => proper i (by omega))
    have last := two_steps a (c (2 * k)) (c (2 * k + 1)) (c (2 * k + 2))
      (avoid _ (by omega)) (avoid _ (by omega)) (avoid _ (by omega))
      (proper _ (by omega)) (proper _ (by omega))
    simpa only [Nat.mul_add, Nat.mul_one] using prefix_eq.trans last

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- A partial assignment is proper on every edge outside the removed hub. -/
def ProperAway (hub : V) (c : V → Palette) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ hub → v ≠ hub → G.Adj u v → c u ≠ c v

/-- Restore a hub while retaining the entire exterior assignment literally. -/
def insert (hub : V) (c : V → Palette) (fresh : Palette)
    (proper : ProperAway (G := G) hub c)
    (unused : ∀ v, G.Adj hub v → fresh ≠ c v) : G.Coloring Palette :=
  .mk (fun v => if v = hub then fresh else c v) (by
    intro u v adjacent
    by_cases hu : u = hub
    · subst u
      have hv := adjacent.ne.symm
      simpa [hv] using unused v adjacent
    · by_cases hv : v = hub
      · subst v
        simpa [hu] using (unused u adjacent.symm).symm
      · simpa [hu,hv] using proper hu hv adjacent)

@[simp] theorem insert_away (hub : V) (c : V → Palette) (fresh : Palette)
    (proper : ProperAway (G := G) hub c)
    (unused : ∀ v, G.Adj hub v → fresh ≠ c v) (v : V) (away : v ≠ hub) :
    insert hub c fresh proper unused v = c v := by
  change (if v = hub then fresh else c v) = c v
  simp [away]

omit [DecidableEq V] in
/-- A degree-two removal lifts every complete exterior colouring. -/
theorem restore_two (hub a b : V) (c : V → Palette)
    (proper : ProperAway (G := G) hub c)
    (neighbors : ∀ v, G.Adj hub v → v = a ∨ v = b) :
    ∃ C : G.Coloring Palette, ∀ v, v ≠ hub → C v = c v := by
  classical
  obtain ⟨fresh,ha,hb⟩ := third_exists (c a) (c b)
  have unused : ∀ v, G.Adj hub v → fresh ≠ c v := by
    intro v hv
    rcases neighbors v hv with rfl | rfl <;> assumption
  exact ⟨insert hub c fresh proper unused,fun v hv => insert_away _ _ _ _ _ v hv⟩

omit [DecidableEq V] in
/-- Both opposite pairs are read in one assignment. Separate existential
choices for the two equalities would not justify this reconstruction. -/
theorem restore_four (hub a b c d : V) (colour : V → Palette)
    (proper : ProperAway (G := G) hub colour)
    (neighbors : ∀ v, G.Adj hub v → v = a ∨ v = b ∨ v = c ∨ v = d)
    (first : colour a = colour c) (second : colour b = colour d) :
    ∃ C : G.Coloring Palette, ∀ v, v ≠ hub → C v = colour v := by
  classical
  obtain ⟨fresh,ha,hb⟩ := third_exists (colour a) (colour b)
  have unused : ∀ v, G.Adj hub v → fresh ≠ colour v := by
    intro v hv
    rcases neighbors v hv with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact first ▸ ha
    · exact second ▸ hb
  exact ⟨insert hub colour fresh proper unused,fun v hv => insert_away _ _ _ _ _ v hv⟩

/-- The geometric even arc supplies the second shared equality for every
colouring of the smaller graph, not merely for a favourable colouring. -/
theorem neighbour_arc_equal {W : Type*} {H : SimpleGraph W}
    (C : H.Coloring Palette) (centre : W) (path : ℕ → W) (k : ℕ)
    (spokes : ∀ i, i ≤ 2 * k → H.Adj (path i) centre)
    (steps : ∀ i, i < 2 * k → H.Adj (path i) (path (i + 1))) :
    C (path 0) = C (path (2 * k)) :=
  even_path (fun i => C (path i)) (C centre) k
    (fun i hi => C.valid (spokes i hi)) (fun i hi => C.valid (steps i hi))

omit [DecidableEq V] in
/-- Whole-colouring reconstruction through a quotient and an actual even
neighbour arc. The quotient's geometry is supplied by the surgery theorem. -/
theorem restore_fold {W : Type*} {H : SimpleGraph W}
    (hub a b c d : V) (q : V → W) (C : H.Coloring Palette)
    (edges : ∀ ⦃u v⦄, u ≠ hub → v ≠ hub → G.Adj u v → H.Adj (q u) (q v))
    (neighbors : ∀ v, G.Adj hub v → v = a ∨ v = b ∨ v = c ∨ v = d)
    (merged : q a = q c) (path : ℕ → W) (k : ℕ)
    (start : path 0 = q b) (finish : path (2 * k) = q d)
    (spokes : ∀ i, i ≤ 2 * k → H.Adj (path i) (q a))
    (steps : ∀ i, i < 2 * k → H.Adj (path i) (path (i + 1))) :
    ∃ D : G.Coloring Palette, ∀ v, v ≠ hub → D v = C (q v) := by
  have parity := neighbour_arc_equal C (q a) path k spokes steps
  rw [start,finish] at parity
  exact restore_four hub a b c d (fun v => C (q v))
    (fun _ _ hu hv h => C.valid (edges hu hv h)) neighbors (congrArg C merged) parity

end FourColor.EulerianStarColouring
