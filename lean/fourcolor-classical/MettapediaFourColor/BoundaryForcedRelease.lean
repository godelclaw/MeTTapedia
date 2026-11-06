import MettapediaFourColor.RegionPolygonSelection

/-!
# Joint boundary release determined by an interior field

Start with a three-colouring outside a region and choose the interior
colours jointly. An exterior vertex is released precisely when its old
colour conflicts with an interior neighbour. All released vertices use
colour four. The two additional conditions are exact: released vertices
are independent, and none touches an interior vertex of colour four.

Thus the release choices can be eliminated without replacing the shared
interior field by independent marginal choices. The theorem proves the
operation and its converse; it does not assert that every geometric region
has an admissible interior field.
-/
namespace FourColor.BoundaryForcedRelease
open Mettapedia.GraphTheory.FourColor EulerianSphere TriangularFlip PolygonHoleBatch
open GoertzelV24FaceDualConnectedness
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} (G : SimpleGraph V) (region : Set V)
  (exterior : V → Fin 3) (inside : V → Fin 4)

/-- A release is forced by an actual edge and the same chosen interior
field used at every other boundary vertex. -/
def Released (u : V) : Prop := u ∉ region ∧
  ∃ v ∈ region, G.Adj u v ∧ inside v = (exterior u).castSucc

def field (v : V) : Fin 4 :=
  if v ∈ region then inside v
  else if Released G region exterior inside v then 3 else (exterior v).castSucc

lemma lower_ne_fourth (c : Fin 3) : c.castSucc ≠ (3 : Fin 4) := by
  intro same
  have values := congrArg Fin.val same
  have bound := c.isLt
  change c.val = 3 at values
  omega

theorem released_in_collar {u : V} (released : Released G region exterior inside u) :
    u ∉ region ∧ ∃ v ∈ region, G.Adj u v := by
  obtain ⟨outside,v,member,edge,_⟩ := released
  exact ⟨outside,v,member,edge⟩

theorem field_inside {v : V} (member : v ∈ region) :
    field G region exterior inside v = inside v := by simp [field,member]

theorem field_released {v : V} (released : Released G region exterior inside v) :
    field G region exterior inside v = 3 := by
  simp [field,released.1,released]

/-- The two boundary conditions suffice for one proper complete field.
No exterior colour is reselected independently at different occurrences. -/
theorem proper
    (outsideProper : ∀ u ∉ region, ∀ v ∉ region, G.Adj u v → exterior u ≠ exterior v)
    (insideProper : ∀ u ∈ region, ∀ v ∈ region, G.Adj u v → inside u ≠ inside v)
    (independent : ∀ u, Released G region exterior inside u →
      ∀ v, Released G region exterior inside v → ¬ G.Adj u v)
    (fourth : ∀ u, Released G region exterior inside u →
      ∀ v ∈ region, G.Adj u v → inside v ≠ 3) :
    ∀ u v, G.Adj u v → field G region exterior inside u ≠ field G region exterior inside v := by
  have boundary (u v : V) (hu : u ∈ region) (hv : v ∉ region) (edge : G.Adj u v) :
      field G region exterior inside u ≠ field G region exterior inside v := by
    by_cases release : Released G region exterior inside v
    · simpa [field,hu,hv,release] using fourth v release u hu edge.symm
    · simp only [field,ite_eq_left hu,ite_eq_right hv,ite_eq_right release]
      intro same
      exact release ⟨hv,u,hu,edge.symm,same⟩
  intro u v edge
  by_cases hu : u ∈ region
  · by_cases hv : v ∈ region
    · simpa [field,hu,hv] using insideProper u hu v hv edge
    · exact boundary u v hu hv edge
  · by_cases hv : v ∈ region
    · exact (boundary v u hv hu edge.symm).symm
    · by_cases ru : Released G region exterior inside u
      · by_cases rv : Released G region exterior inside v
        · exact (independent u ru v rv edge).elim
        · simpa [field,hu,hv,ru,rv] using (lower_ne_fourth (exterior v)).symm
      · by_cases rv : Released G region exterior inside v
        · simpa [field,hu,hv,ru,rv] using lower_ne_fourth (exterior u)
        · simp only [field,ite_eq_right hu,ite_eq_right hv,ite_eq_right ru,ite_eq_right rv]
          intro same
          exact outsideProper u hu v hv edge
            (Fin.ext (congrArg (fun z : Fin 4 => z.val) same))

/-- In every extension that only changes exterior vertices to colour four,
the released vertices above are necessary. Extra releases can be removed. -/
theorem release_necessary (C : G.Coloring (Fin 4))
    (agrees : ∀ v ∈ region, inside v = C v)
    (outside : ∀ u ∉ region, C u = (exterior u).castSucc ∨ C u = 3)
    {u : V} (released : Released G region exterior inside u) : C u = 3 := by
  obtain ⟨hu,v,hv,edge,same⟩ := released
  rcases outside u hu with original | fourth
  · exact (C.valid edge (original.trans ((agrees v hv).symm.trans same).symm)).elim
  · exact fourth

/-- Any successful extension in this operation's domain supplies the two
conditions, with its literal common interior colours. -/
theorem necessary (C : G.Coloring (Fin 4))
    (agrees : ∀ v ∈ region, inside v = C v)
    (outside : ∀ u ∉ region, C u = (exterior u).castSucc ∨ C u = 3) :
    (∀ u, Released G region exterior inside u →
      ∀ v, Released G region exterior inside v → ¬ G.Adj u v) ∧
    (∀ u, Released G region exterior inside u →
      ∀ v ∈ region, G.Adj u v → inside v ≠ 3) := by
  have forced {u : V} (hu : Released G region exterior inside u) : C u = 3 :=
    release_necessary G region exterior inside C agrees outside hu
  constructor
  · intro u hu v hv edge
    exact C.valid edge ((forced hu).trans (forced hv).symm)
  · intro u hu v hv edge same
    exact C.valid edge ((forced hu).trans ((agrees v hv).symm.trans same).symm)

/-- Exact elimination of the release set. Every additional constraint
relates two interior choices connected by a literal path of length two
or three through the exterior. No independent port possibility replaces
either endpoint's value. -/
theorem conditions_iff :
    ((∀ u, Released G region exterior inside u →
        ∀ v, Released G region exterior inside v → ¬ G.Adj u v) ∧
      (∀ u, Released G region exterior inside u →
        ∀ v ∈ region, G.Adj u v → inside v ≠ 3)) ↔
    ((∀ u ∉ region, ∀ v ∈ region, ∀ w ∈ region,
        G.Adj u v → G.Adj u w →
        ¬(inside v = (exterior u).castSucc ∧ inside w = 3)) ∧
      (∀ u ∉ region, ∀ z ∉ region, G.Adj u z →
        ∀ v ∈ region, ∀ w ∈ region, G.Adj u v → G.Adj z w →
        ¬(inside v = (exterior u).castSucc ∧ inside w = (exterior z).castSucc))) := by
  constructor
  · rintro ⟨independent,fourth⟩
    constructor
    · rintro u hu v hv w hw uv uw ⟨col,four⟩
      exact fourth u ⟨hu,v,hv,uv,col⟩ w hw uw four
    · rintro u hu z hz uz v hv w hw uv zw ⟨cv,cw⟩
      exact independent u ⟨hu,v,hv,uv,cv⟩ z ⟨hz,w,hw,zw,cw⟩ uz
  · rintro ⟨two,three⟩
    constructor
    · rintro u ⟨hu,v,hv,uv,cv⟩ z ⟨hz,w,hw,zw,cw⟩ uz
      exact three u hu z hz uz v hv w hw uv zw ⟨cv,cw⟩
    · rintro u ⟨hu,v,hv,uv,cv⟩ w hw uw four
      exact two u hu v hv w hw uv uw ⟨cv,four⟩

variable {E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The actual native consumer: the released region determines independent
holes, one spherical filling, joint parity cancellation and strict dart
descent. The hypotheses concern the displayed operation, not an assumed
colouring of the whole input. Geometric existence of the interior field
remains a separate obligation. -/
theorem polygonal_reduction (rotation : RotationSystem V E) (geometry : Geometry rotation)
    (short : ∀ x, degree rotation x = 5 ∨ degree rotation x = 6)
    (simple : ∀ x, SimpleAt rotation x)
    (odd : ∃ x, ¬Even (degree rotation x))
    (outsideProper : ∀ u ∉ region, ∀ v ∉ region,
      (rotationPrimalGraph rotation).Adj u v → exterior u ≠ exterior v)
    (insideProper : ∀ u ∈ region, ∀ v ∈ region,
      (rotationPrimalGraph rotation).Adj u v → inside u ≠ inside v)
    (independent : ∀ u, Released (rotationPrimalGraph rotation) region exterior inside u →
      ∀ v, Released (rotationPrimalGraph rotation) region exterior inside v →
        ¬(rotationPrimalGraph rotation).Adj u v)
    (fourth : ∀ u, Released (rotationPrimalGraph rotation) region exterior inside u →
      ∀ v ∈ region, (rotationPrimalGraph rotation).Adj u v → inside v ≠ 3) :
    ∃ (n : ℕ) (hubs : Fin n → V) (admitted : Admissible rotation hubs)
      (p : Program rotation geometry hubs),
      0 < n ∧ p.output.Cancel ∧
      (∀ i, hubs i ∈ region ∨ Released (rotationPrimalGraph rotation) region exterior inside (hubs i)) ∧
      Fintype.card p.output.rotation.D + 6*n = Fintype.card rotation.D ∧
      Fintype.card p.output.rotation.D < Fintype.card rotation.D := by
  let H := rotationPrimalGraph rotation
  let C : H.Coloring (Fin 4) := .mk (field H region exterior inside)
    (fun {u v} => proper H region exterior inside outsideProper insideProper independent fourth u v)
  let allowed : Set V := region ∪ {u | Released H region exterior inside u}
  have outside : ∀ x, x ∉ allowed → C x ≠ 3 := by
    intro x hx
    have facts : x ∉ region ∧ ¬Released H region exterior inside x := by
      simpa [allowed] using hx
    change field H region exterior inside x ≠ 3
    simpa [field,facts.1,facts.2] using lower_ne_fourth (exterior x)
  obtain ⟨n,hubs,admitted,p,cancel,locations,_⟩ :=
    RegionPolygonSelection.supplied rotation geometry short simple C allowed outside
  have positive := PolygonColourNormalForm.nonempty_of_odd rotation geometry p cancel odd
  exact ⟨n,hubs,admitted,p,positive,cancel,locations,p.output.darts,
    p.output.strict_darts positive⟩

end
end FourColor.BoundaryForcedRelease
