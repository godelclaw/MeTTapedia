import MettapediaFourColor.HexTurnAssemble

/-!
# A local test on the outside contacts supplies the shared bit
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {D : V → Prop}
  {x y z a b c i j k : V} {l t : V → F2} {p : V → Paint}

/-- A vertex outside D has a fork if it borders two neighbours
of one another in D. No choice of a colouring enters this test. -/
def Fork (G : SimpleGraph V) (D : V → Prop) (v : V) :=
  ∃ x y, D x ∧ D y ∧ G.Adj x y ∧ G.Adj x v ∧ G.Adj y v

def Varied (M : V → Prop) (a b c : V) :=
  (M a ∨ M b ∨ M c) ∧ (¬ M a ∨ ¬ M b ∨ ¬ M c)

def Mixed (G : SimpleGraph V) (D : V → Prop) :=
  ∀ ⦃x y z a b c i j k⦄, Tile G D x y z a b c i j k →
    Varied (Fork G D) a b c

def flag (M : V → Prop) (v : V) : F2 := if M v then 1 else 0

theorem Tile.fork (h : Tile G D x y z a b c i j k) : Fork G D k :=
  ⟨x,y,h.first.inside,h.second.inside,h.first.adj.1,
    h.first.adj.2.2.2.2,h.second.adj.2.2.2.1⟩

theorem turn_of_varied {M : V → Prop} (var : Varied M a b c) (f : F2) :
    Turn (flag M a) (flag M b) (flag M c) f f f := by
  apply (turn_constant _ _ _ _).mpr
  have eq (s t : V) (e : flag M s = flag M t) : M s ↔ M t := by
    by_cases h : M s <;> by_cases k : M t <;> simp [flag,h,k] at e ⊢
  rintro ⟨u,v⟩
  have ab := eq _ _ u
  have bc := eq _ _ v
  unfold Varied at var
  tauto

theorem matches_of_test {M : V → Prop}
    (shared : ∀ w, Fork G D w → M w)
    (mixed : ∀ ⦃x y z a b c i j k⦄, Tile G D x y z a b c i j k → Varied M a b c) :
    Matches G D (flag M) := by
  intro x y z a b c i j k h
  have one (w) (m : Fork G D w) : flag M w = 1 := ite_eq_left (shared _ m)
  rw [one _ h.next.fork,one _ h.next.next.fork,one _ h.fork]
  exact turn_of_varied (mixed h) _

theorem Mixed.matches (m : Mixed G D) : Matches G D (flag (Fork G D)) :=
  matches_of_test (fun _ f => f) m

theorem Proper.four (ok : Proper G p) : G.Colorable 4 := by
  let e : Paint ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  exact ⟨SimpleGraph.Coloring.mk (e ∘ p) (fun {_ _} a q => ok _ a (e.injective q))⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (rotation : SimpleGraphDartRotation.Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
include sphere

/-- Only the second bit is supplied. The actual spherical embedding
supplies the two palettes, and the conclusion retains the full field. -/
theorem fill (packed : Packed G D) (cov : Covered G D) (ok : Matches G D t) :
    ∃ l p, Level G D l ∧ Outside D l t p ∧ Proper G p := by
  obtain ⟨l,s⟩ := gradient rotation sphere packed cov
  obtain ⟨p,h,e⟩ := (extends_iff packed s).mpr ok
  exact ⟨l,p,s,h,e⟩

/-- In a mixed packing the whole second bit is read off from the graph. -/
theorem colourable (packed : Packed G D) (cov : Covered G D) (m : Mixed G D) :
    G.Colorable 4 := by
  obtain ⟨_,_,_,_,p⟩ := fill rotation sphere packed cov m.matches
  exact p.four

theorem degree_five_clusters (packed : Packed G (fun v => G.degree v = 5))
    (cov : Covered G (fun v => G.degree v = 5)) (m : Mixed G (fun v => G.degree v = 5)) :
    G.Colorable 4 :=
  colourable rotation sphere packed cov m

end
end FourColor.HexTurn
