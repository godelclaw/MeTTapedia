import MettapediaFourColor.HexTurnPotential
import MettapediaFourColor.HexTurnTile

/-!
# How triangles of degree five prescribe a binary potential
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V : Type}

structure Corner (G : SimpleGraph V) (D : V → Prop) (x y z a j k : V) : Prop where
  inside : D x
  one : ¬ D a
  north : ¬ D j
  south : ¬ D k
  rim : ∀ w, G.Adj x w ↔ w = y ∨ w = z ∨ w = a ∨ w = j ∨ w = k
  free : ¬ G.Adj y a
  far : ¬ G.Adj z a
  apart : ¬ G.Adj j k

/-- The three single contacts are a,b,c. Each other site touches
two of x,y,z and is named opposite the vertex it misses. -/
structure Tile (G : SimpleGraph V) (D : V → Prop) (x y z a b c i j k : V) : Prop where
  first : Corner G D x y z a j k
  second : Corner G D y z x b k i
  third : Corner G D z x y c i j

def Packed (G : SimpleGraph V) (D : V → Prop) :=
  ∀ x, D x → ∃ y z a b c i j k, Tile G D x y z a b c i j k

def Covered (G : SimpleGraph V) (D : V → Prop) :=
  ∀ ⦃x y z⦄, G.Adj x y → G.Adj y z → G.Adj z x → D x ∨ D y ∨ D z

def Cross (G : SimpleGraph V) (D : V → Prop) (x y : V) :=
  (D x ∨ D y) ∧ ∃ z, D z ∧ G.Adj x z ∧ G.Adj y z

def tick (G : SimpleGraph V) (D : V → Prop) (x y : V) : F2 :=
  if Cross G D x y then 0 else 1

variable {G : SimpleGraph V} {D : V → Prop}
  {x y z a b c i j k : V} {l t : V → F2} {p : V → Color}

theorem tick_symm (G : SimpleGraph V) (D : V → Prop) (x y : V) :
    tick G D x y = tick G D y x := by
  have e : Cross G D x y ↔ Cross G D y x :=
    and_congr or_comm (exists_congr fun _ => and_congr_right fun _ => and_comm)
  simp only [tick, e]

theorem tick_out (hx : ¬ D x) (hy : ¬ D y) : tick G D x y = 1 :=
  ite_eq_right (fun h => h.1.elim hx hy)

theorem Corner.adj (h : Corner G D x y z a j k) :
    G.Adj x y ∧ G.Adj x z ∧ G.Adj x a ∧ G.Adj x j ∧ G.Adj x k := by
  simp [h.rim]

theorem Corner.single (h : Corner G D x y z a j k) : tick G D x a = 1 := by
  apply ite_eq_right
  rintro ⟨_,u,d,xu,au⟩
  rcases (h.rim u).mp xu with rfl|rfl|rfl|rfl|rfl
  · exact h.free au.symm
  · exact h.far au.symm
  · exact h.one d
  · exact h.north d
  exact h.south d

theorem Tile.next (h : Tile G D x y z a b c i j k) : Tile G D y z x b c a j k i :=
  ⟨h.second,h.third,h.first⟩

theorem Tile.edges (h : Tile G D x y z a b c i j k) :
    tick G D x y = 0 ∧ tick G D x j = 0 ∧ tick G D x k = 0 := by
  obtain ⟨xy,xz,_⟩ := h.first.adj
  exact ⟨ite_eq_left ⟨.inl h.first.inside,z,h.third.inside,xz,h.second.adj.1⟩,
    ite_eq_left ⟨.inl h.first.inside,z,h.third.inside,xz,h.third.adj.2.2.2.2.symm⟩,
    ite_eq_left ⟨.inl h.first.inside,y,h.second.inside,xy,h.second.adj.2.2.2.1.symm⟩⟩

private theorem close_first (packed : Packed G D) (dx : D x)
    (xy : G.Adj x y) (yz : G.Adj y z) (zx : G.Adj z x) :
    tick G D x y + tick G D y z + tick G D z x = 0 := by
  obtain ⟨u,v,a,b,c,i,j,k,h⟩ := packed _ dx
  have h₁ := h.first.single
  have ⟨h₂,h₃,h₄⟩ := h.edges
  have h₅ := h.next.next.edges.1
  by_cases dy : D y
  · have e : tick G D y z = 0 := ite_eq_left ⟨.inl dy,x,dx,xy.symm,zx⟩
    have f : tick G D z x = 0 := ite_eq_left ⟨.inr dx,y,dy,yz.symm,xy⟩
    rw [e,f,add_zero,add_zero]
    rcases (h.first.rim _).mp xy with rfl|rfl|rfl|rfl|rfl
    · exact h₂
    · exact (tick_symm _ _ _ _).trans h₅
    · exact (h.first.one dy).elim
    · exact (h.first.north dy).elim
    exact (h.first.south dy).elim
  by_cases dz : D z
  · have e : tick G D x y = 0 := ite_eq_left ⟨.inl dx,z,dz,zx.symm,yz⟩
    have f : tick G D y z = 0 := ite_eq_left ⟨.inr dz,x,dx,xy.symm,zx⟩
    rw [e,f,zero_add,zero_add]
    rcases (h.first.rim _).mp zx.symm with rfl|rfl|rfl|rfl|rfl
    · exact (tick_symm _ _ _ _).trans h₂
    · exact h₅
    · exact (h.first.one dz).elim
    · exact (h.first.north dz).elim
    exact (h.first.south dz).elim
  have opts (w : V) (a₁ : G.Adj x w) (a₂ : ¬ D w) : w = a ∨ w = j ∨ w = k := by
    rcases (h.first.rim _).mp a₁ with rfl|rfl|t
    · exact (a₂ h.second.inside).elim
    · exact (a₂ h.third.inside).elim
    exact t
  rw [tick_out dy dz, tick_symm _ _ z x]
  rcases opts y xy dy with rfl|rfl|rfl <;>
    rcases opts z zx.symm dz with rfl|rfl|rfl
  all_goals first
    | exact (yz.ne rfl).elim
    | exact (h.first.apart yz).elim
    | exact (h.first.apart yz.symm).elim
    | simp [h₁,h₃,h₄]

theorem tick_closed (packed : Packed G D) (cov : Covered G D)
    (x y z : V) (xy : G.Adj x y) (yz : G.Adj y z) (zx : G.Adj z x) :
    tick G D x y + tick G D y z + tick G D z x = 0 := by
  rcases cov xy yz zx with dx|dy|dz
  · exact close_first packed dx xy yz zx
  · rw [add_assoc,add_comm,close_first packed dy yz zx xy]
  rw [add_comm,← add_assoc,close_first packed dz zx xy yz]

theorem gradient [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (rotation : SimpleGraphDartRotation.Data G)
    (sphere : SphericalSixStarSupply.Sphere G rotation)
    (packed : Packed G D) (cov : Covered G D) :
    ∃ l : V → F2, ∀ ⦃x y⦄, G.Adj x y → l x + l y = tick G D x y :=
  potential rotation sphere _ (tick_symm _ _) (tick_closed packed cov)

end
end FourColor.HexTurn
