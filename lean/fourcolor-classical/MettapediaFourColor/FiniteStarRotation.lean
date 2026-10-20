import MettapediaFourColor.TriangularRotationSphere
import MettapediaFourColor.SeparatedStarPacking

/-!
# Actual graph rotations from finite cyclic neighbour lists

Complete neighbour lists define the simple graph. Checked inverse steps
and within-row traversal witnesses define its cyclic vertex rotation.
An actual descending parent tree supplies connectedness. The constructor
uses the existing graph-dart representation throughout.
-/

namespace FourColor.RankedGraphConnectivity

open SimpleGraph

theorem connected {V : Type*} (G : SimpleGraph V) (root : V) (parent : V → V) (rank : V → ℕ)
    (descending : ∀ v, v ≠ root → G.Adj v (parent v) ∧ rank (parent v) < rank v) :
    G.Connected := by
  classical
  have all : ∀ n, ∀ v, rank v = n → G.Reachable v root := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v value
      by_cases same : v = root
      · subst v; exact .refl _
      · have step := descending v same
        exact step.1.reachable.trans (ih (rank (parent v)) (by omega) (parent v) rfl)
  let : Nonempty V := ⟨root⟩
  exact ⟨fun x y => (all (rank x) x rfl).trans (all (rank y) y rfl).symm⟩

end FourColor.RankedGraphConnectivity

namespace FourColor.FiniteStarRotation

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

variable {V : Type*} [DecidableEq V] (star : V → List V)
  (symmetric : ∀ u v, v ∈ star u → u ∈ star v) (loopless : ∀ u, u ∉ star u)

def graph : SimpleGraph V where
  Adj u v := v ∈ star u
  symm := ⟨symmetric⟩
  loopless := ⟨loopless⟩

instance : DecidableRel (graph star symmetric loopless).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∈ star _))

def next (u v : V) : V := (star u).getD (((star u).idxOf v + 1) % (star u).length) v

def prev (u v : V) : V :=
  (star u).getD (((star u).idxOf v + (star u).length - 1) % (star u).length) v

def Steps : Prop := ∀ u v, v ∈ star u →
  next star u v ∈ star u ∧ prev star u v ∈ star u ∧
    prev star u (next star u v) = v ∧ next star u (prev star u v) = v

def walk (u : V) : ℕ → V → V
  | 0, v => v
  | n + 1, v => next star u (walk u n v)

variable (steps : Steps star) (outer : (graph star symmetric loopless).Dart)

def rotation : SimpleGraphDartRotation.Data (graph star symmetric loopless) where
  vertexRotation := {
    toFun := fun d => ⟨(d.fst, next star d.fst d.snd), (steps d.fst d.snd d.adj).1⟩
    invFun := fun d => ⟨(d.fst, prev star d.fst d.snd), (steps d.fst d.snd d.adj).2.1⟩
    left_inv := fun d => SimpleGraph.Dart.ext _ _
      (Prod.ext rfl (steps d.fst d.snd d.adj).2.2.1)
    right_inv := fun d => SimpleGraph.Dart.ext _ _
      (Prod.ext rfl (steps d.fst d.snd d.adj).2.2.2) }
  vertexRotation_fst := fun _ => rfl
  outer := outer

theorem pow_reading (n : ℕ) (d : (graph star symmetric loopless).Dart) :
    (((rotation star symmetric loopless steps outer).vertexRotation ^ n) d).fst = d.fst ∧
    (((rotation star symmetric loopless steps outer).vertexRotation ^ n) d).snd =
      walk star d.fst n d.snd := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [pow_succ', Equiv.Perm.mul_apply]
    exact ⟨ih.1, by change next _ _ _ = _; rw [ih.1, ih.2]; rfl⟩

theorem cyclic
    (reaches : ∀ u, (star u).all (fun v => (star u).all (fun w =>
      decide (walk star u (((star u).idxOf w + (star u).length - (star u).idxOf v) %
        (star u).length) v = w))) = true) :
    (rotation star symmetric loopless steps outer).IsVertexwiseCyclic := by
  intro u
  let R := rotation star symmetric loopless steps outer
  refine ⟨⟨?_, R.vertexRotation.injective.injOn, ?_⟩, ?_⟩
  · intro d hd
    exact (R.vertexRotation_fst d).trans hd
  · intro d hd
    exact ⟨R.vertexRotation.symm d, hd, Equiv.apply_symm_apply _ d⟩
  · intro x hx y hy
    have xmem : x.snd ∈ star u := hx ▸ x.adj
    have ymem : y.snd ∈ star u := hy ▸ y.adj
    have same := (List.all_eq_true.mp ((List.all_eq_true.mp (reaches u)) x.snd xmem))
      y.snd ymem
    let n := ((star u).idxOf y.snd + (star u).length - (star u).idxOf x.snd) %
      (star u).length
    have value : walk star u n x.snd = y.snd := of_decide_eq_true same
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast]
    apply SimpleGraph.Dart.ext
    exact Prod.ext ((pow_reading star symmetric loopless steps outer n x).1.trans
      (hx.trans hy.symm))
      ((pow_reading star symmetric loopless steps outer n x).2.trans (by rwa [hx]))

omit [DecidableEq V] steps outer in
theorem connected (root : V) (parent : V → V) (rank : V → ℕ)
    (descending : ∀ v, v ≠ root → parent v ∈ star v ∧ rank (parent v) < rank v) :
    (graph star symmetric loopless).Connected :=
  RankedGraphConnectivity.connected _ root parent rank descending

omit [DecidableEq V] steps outer symmetric loopless in
theorem level_along_walk {G : SimpleGraph V} (level : V → ℕ)
    (step : ∀ u v, G.Adj u v → level v ≤ level u + 1)
    {u v : V} (walk : G.Walk u v) : level v ≤ level u + walk.length := by
  induction walk with
  | nil => exact Nat.le_refl _
  | cons edge tail ih =>
    have edge_bound := step _ _ edge
    simp only [SimpleGraph.Walk.length_cons]
    omega

omit steps outer symmetric loopless in
/-- A checked level function certifies separation without constructing
or evaluating the concrete recursive ball. -/
theorem not_mem_ball_of_level (G : SimpleGraph V) [G.LocallyFinite]
    (level : V → ℕ) (step : ∀ u v, G.Adj u v → level v ≤ level u + 1)
    (u v : V) (r : ℕ) (apart : level u + r < level v) :
    v ∉ SeparatedStarPacking.ball G u r := by
  intro near
  obtain ⟨walk, bound⟩ := (SeparatedStarPacking.mem_ball_iff G u v r).mp near
  have growth := level_along_walk level step walk
  omega

omit steps outer in
theorem degree_eq_length [Fintype V] (nodup : ∀ u, (star u).Nodup) (u : V) :
    (graph star symmetric loopless).degree u = (star u).length := by
  have neighbors : (graph star symmetric loopless).neighborFinset u = (star u).toFinset := by
    ext v
    exact ((graph star symmetric loopless).mem_neighborFinset u v).trans List.mem_toFinset.symm
  rw [← card_neighborFinset_eq_degree, neighbors, List.toFinset_card_of_nodup (nodup u)]

end FourColor.FiniteStarRotation
