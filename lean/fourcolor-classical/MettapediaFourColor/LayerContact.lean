import MettapediaFourColor.LayerSupply

/-! # Picking a source from the contact graph of the sixes

Two branching vertices of the induced graph on degree-six vertices
can single out a common neighbour. Every symmetry then preserves the
distance layers from this vertex.
-/
namespace FourColor.Layer
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} {G : SimpleGraph V} {h : V → ℕ}

theorem Levels.unique {k : V → ℕ} (a : Levels G h) (b : Levels G k)
    (same : ∀ v, h v = 0 ↔ k v = 0) : h = k := by
  funext u
  obtain ⟨x,hx,p,hp⟩ := a.attained u
  obtain ⟨y,hy,q,hq⟩ := b.attained u
  have t := a.bound q
  have s := b.bound p
  rw [(same y).mpr hy,hq] at t
  rw [(same x).mp hx,hp] at s
  omega

variable [Fintype V] [DecidableRel G.Adj]

def Branch (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :=
  G.degree u = 6 ∧ ∃ x y z, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
    G.Adj u x ∧ G.Adj u y ∧ G.Adj u z ∧
    G.degree x = 6 ∧ G.degree y = 6 ∧ G.degree z = 6

def Pivot (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :=
  G.degree u = 6 ∧ ∃ x y, x ≠ y ∧ G.Adj u x ∧ G.Adj u y ∧ Branch G x ∧ Branch G y

theorem Branch.move (a : G ≃g G) {v} (b : Branch G v) : Branch G (a v) := by
  obtain ⟨d,x,y,z,xy,yz,xz,f,g,k,i,j,l⟩ := b
  exact ⟨(a.degree_eq _).trans d,a x,a y,a z,a.injective.ne xy,a.injective.ne yz,
    a.injective.ne xz,a.map_rel_iff.mpr f,a.map_rel_iff.mpr g,a.map_rel_iff.mpr k,
    (a.degree_eq _).trans i,(a.degree_eq _).trans j,(a.degree_eq _).trans l⟩

theorem Pivot.move (a : G ≃g G) {v} (p : Pivot G v) : Pivot G (a v) := by
  obtain ⟨d,x,y,xy,e,f,b,c⟩ := p
  exact ⟨(a.degree_eq _).trans d,a x,a y,a.injective.ne xy,
    a.map_rel_iff.mpr e,a.map_rel_iff.mpr f,b.move a,c.move a⟩

variable [DecidableEq V] (r : Data G) (s : SphericalSixStarSupply.Sphere G r)

include s in
/-- The zero set is defined by contacts alone. Connected shells without
flat triangles and a symmetry moving every odd vertex pay the parity test. -/
theorem contact (l : Levels G h) (root : ∀ v, h v = 0 ↔ Pivot G v)
    (t : NoFlat G h)
    (conn : ∀ u v, h u = h v → (horizontal G (bit h)).Reachable u v)
    (a : G ≃g G) (inv : Function.Involutive a)
    (moves : ∀ u, Odd (G.degree u) → a u ≠ u) :
    ∃ q, Alternates G (bit h) q := by
  apply symmetric r s l t conn a inv _ moves
  have same := (l.transport a.symm).unique l (by
    intro v
    change h (a v) = 0 ↔ h v = 0
    rw [root,root]
    exact ⟨fun p => by simpa using p.move a.symm,fun p => p.move a⟩)
  exact congrFun same

end
end FourColor.Layer
