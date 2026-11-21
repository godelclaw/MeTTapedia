import MettapediaFourColor.FourFoldFourColouring

/-!
# Joint reconstruction from three actual neighbour images

One complete target colouring fixes every retained source colour. Each
deleted vertex sees at most three target vertices and therefore has a spare
fourth colour. An independent deleted set permits all these choices together.
The hypotheses concern actual edges and one shared vertex map; separate
marginal colour possibilities are not used.
-/
namespace FourColor.ThreeImageReconstruction
open SimpleGraph

variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
  (deleted : Set V) (project : V → W) (ports : V → Fin 3 → W)

theorem reconstruct
    (independent : ∀ u ∈ deleted, ∀ v ∈ deleted, ¬ G.Adj u v)
    (retained : ∀ u v, u ∉ deleted → v ∉ deleted → G.Adj u v →
      H.Adj (project u) (project v))
    (neighbours : ∀ u ∈ deleted, ∀ v, G.Adj u v → ∃ i, project v = ports u i)
    (C : H.Coloring (Fin 4)) :
    ∃ full : G.Coloring (Fin 4), ∀ v, v ∉ deleted → full v = C (project v) := by
  classical
  have spare (u : V) : ∃ fresh : Fin 4,
      fresh ≠ C (ports u 0) ∧ fresh ≠ C (ports u 1) ∧ fresh ≠ C (ports u 2) :=
    FourFoldFourColouring.unused _ _ _
  let fresh (u : V) : Fin 4 := (spare u).choose
  have avoids (u : V) (i : Fin 3) : fresh u ≠ C (ports u i) := by
    have all := (spare u).choose_spec
    fin_cases i
    · exact all.1
    · exact all.2.1
    · exact all.2.2
  let value (u : V) : Fin 4 := if u ∈ deleted then fresh u else C (project u)
  have valid {u v : V} (edge : G.Adj u v) : value u ≠ value v := by
    by_cases left : u ∈ deleted
    · have right : v ∉ deleted := fun h => independent u left v h edge
      obtain ⟨i, same⟩ := neighbours u left v edge
      simpa only [value, ite_eq_left left, ite_eq_right right, same] using avoids u i
    · by_cases right : v ∈ deleted
      · obtain ⟨i, same⟩ := neighbours v right u edge.symm
        simpa only [value, ite_eq_right left, ite_eq_left right, same] using (avoids v i).symm
      · simpa only [value, ite_eq_right left, ite_eq_right right] using
          C.valid (retained u v left right edge)
  exact ⟨.mk value (fun edge => valid edge), fun v outside => by
    change (if v ∈ deleted then _ else _) = _
    exact ite_eq_right outside⟩

theorem single (hub : V) (next : V → W) (boundary : Fin 3 → W)
    (retained : ∀ u v, u ≠ hub → v ≠ hub → G.Adj u v → H.Adj (next u) (next v))
    (neighbours : ∀ v, G.Adj hub v → ∃ i, next v = boundary i)
    (C : H.Coloring (Fin 4)) :
    ∃ full : G.Coloring (Fin 4), ∀ v, v ≠ hub → full v = C (next v) := by
  apply reconstruct G H {hub} next (fun _ => boundary) ?_ ?_ ?_ C
  · intro u hu v hv
    have left : u = hub := hu
    have right : v = hub := hv
    subst u
    subst v
    exact G.loopless.irrefl _
  · simpa only [Set.mem_singleton_iff] using retained
  · intro u hu v edge
    have same : u = hub := hu
    subst u
    exact neighbours v edge
end FourColor.ThreeImageReconstruction
