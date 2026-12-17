import MettapediaFourColor.LocalPolarFootprint
import MettapediaFourColor.LocalMinimumWidth

/-! A neutral move must release one edge at each pole -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

theorem must_release (g : Geometry (graph n)) (u : Actual (graph n))
    (h : value u ≤ value (origin n)) (ne : u.val.1 ≠ (origin n).val.1) (b : Bool) :
    ∃ t, ¬Held u.val.1 (arm n b t) 1 := by
  by_contra! neg
  have f : Free u.val.1 (pole n b) := by
    intro x e
    obtain ⟨j,rfl⟩ := (show ∃ j, port (pole n b) j = x from u.property.sub e)
    exact away u.property (neg j) (i := 0) (by decide) (by cases b <;> exact e.symm)
  rw [origin_rank] at h
  exact ne (pinned g u.property ⟨f,neg⟩ h)

section
attribute [local instance] Classical.propDecidable
private def pool {X : Type} [Fintype X] (M : SimpleGraph X) := M.edgeFinset

private theorem pool_mem {X : Type} [Fintype X] {H : SimpleGraph X} {v u : X} :
    s(v,u) ∈ pool H ↔ H.Adj v u := mem_edgeFinset

theorem stuck₃ (g : Geometry (graph n)) (u : Actual (graph n))
    (w : Leg (Width 3) (origin n) u) (h : value u ≤ value (origin n)) :
    u.val.1 = (origin n).val.1 := by
  by_contra ne
  choose t f using must_release g u h ne
  let a := origin n
  let M := a.val.1
  let N := u.val.1
  have loss : 2 ≤ size (M \ N) := by
    let edge (b : Bool) := s(arm n b (t b),port (arm n b (t b)) 1)
    have sub (b) : edge b ∈ pool (M \ N) :=
      pool_mem.mpr ⟨((begins n).uses _ _).mpr rfl,f b⟩
    have d : edge false ≠ edge true := by
      simp [edge,arm,port,pin]
    have x : {edge false,edge true} ⊆ pool (M \ N) := by
      intro e m
      rcases Finset.mem_insert.mp m with rfl|z
      · exact sub false
      exact (Finset.mem_singleton.mp z).symm ▸ sub true
    have j := Finset.card_le_card x
    rw [Finset.card_pair d] at j
    exact j
  have startSize := count (G := graph n) (M := M) ⟨a.property.sub,a.property.unique⟩
  have endSize := count (G := graph n) (M := N) ⟨u.property.sub,u.property.unique⟩
  have d := delta M N
  have q : size (M \ N) + size (N \ M) ≤ 3 := edit_count.mp w
  change rank N ≤ rank M at h
  omega
end

theorem immobile (g : Geometry (graph n)) (u : Actual (graph n))
    (d : NeutralPath (Width 3) (origin n) u) : value u = 2 := by
  have m := NeutralPath.fixed (stuck₃ g) d
  exact (congrArg rank m).trans (origin_rank n)

end
end FourColor.Augment.Local.Polar
