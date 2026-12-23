import MettapediaFourColor.LocalPortDual

/-!
# Reachability across the two representations

Fixing an edge colour amounts to preserving exactly the dual edges
of that Klein difference. On each side this suffices to realize all
remaining freedom by whole components. The two directions below
start and end at specified witnesses, even before taking palette
orbits. They make no assertion about equality of distances.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {x y : V} {f h : Sym2 V → Ink} {p q : Face D → Ink} {a : Ink}

include sphere in
theorem support_iff (o : Opened G x y f) (t : Opened G x y h)
    (b : Reads D x y p f) (c : Reads D x y q h) :
    inkPair G f a = inkPair G h a ↔
      ∀ ⦃i j⦄, (exterior D x y).Adj i j → (p i + p j = a ↔ q i + q j = a) := by
  have test (d : G.Dart) (ne : d.edge ≠ s(x, y)) :
      ((inkPair G f a).Adj d.fst d.snd ↔ (inkPair G h a).Adj d.fst d.snd) ↔
      (p (left D d) + p (left D d.symm) = a ↔ q (left D d) + q (left D d.symm) = a) := by
    rw [b.edge ne,c.edge ne]
    have nf : f d.edge ≠ 0 := mt (o.zero _ _ d.adj).mp ne
    have nh : h d.edge ≠ 0 := mt (t.zero _ _ d.adj).mp ne
    change (G.Adj d.fst d.snd ∧ (f d.edge = 0 ∨ f d.edge = a) ↔
      G.Adj d.fst d.snd ∧ (h d.edge = 0 ∨ h d.edge = a)) ↔ _
    rw [and_iff_right d.adj,and_iff_right d.adj,or_iff_right nf,or_iff_right nh]
  constructor
  · rintro same _ _ ⟨_,d,ne,rfl,rfl⟩
    exact (test d ne).mp (by rw [same])
  intro same
  ext i j
  by_cases ij : G.Adj i j
  · by_cases eq : s(i,j) = s(x,y)
    · simp [inkPair,ij,(o.zero _ _ ij).mpr eq,(t.zero _ _ ij).mpr eq]
    let d : G.Dart := ⟨(i,j),ij⟩
    exact (test d eq).mpr (same (link D sphere eq))
  simp [inkPair,ij]

include sphere in
theorem to_vertices (g : Geometry G) (o : Opened G x y f)
    (b : Reads D x y p f) (c : Reads D x y q h) (w : Walk G x y f h) :
    Vertex.Route (exterior D x y) p q := by
  induction w generalizing q with
  | refl =>
    exact Vertex.from_support (b.proper o) (c.proper o) (a := (0,1)) (by decide)
      ((support_iff sphere o o b c).mp rfl)
  | tail before step ih =>
    obtain ⟨a,r,z⟩ := step
    have t := preserved o before
    obtain ⟨l,u⟩ := integrate D sphere g t
    exact (ih u).trans (Vertex.from_support (u.proper t) (c.proper (z.opened t)) z.colour
      ((support_iff sphere t (z.opened t) u c).mp (z.fixed t).symm))

include sphere in
theorem to_edges (g : Geometry G) (o : Opened G x y f) (t : Opened G x y h)
    (b : Reads D x y p f) (c : Reads D x y q h) (w : Vertex.Route (exterior D x y) p q) :
    Walk G x y f h := by
  induction w generalizing h with
  | refl =>
    exact (all_choices g o t (a := (0,1)) (by decide)
      ((support_iff sphere o t b c).mpr (fun _ _ _ => Iff.rfl))).walk
  | tail before step ih =>
    obtain ⟨a,nz,r,rfl⟩ := step
    have l := Vertex.route_proper (b.proper o) before
    obtain ⟨u,v⟩ := project D sphere g o.edge l
    exact (ih u v).trans (all_choices g u t nz
      ((support_iff sphere u t v c).mpr (fun _ _ e => (Vertex.flip_at l e).2))).walk

include sphere in
theorem reachability (g : Geometry G) (o : Opened G x y f) (t : Opened G x y h)
    (b : Reads D x y p f) (c : Reads D x y q h) :
    Walk G x y f h ↔ Vertex.Route (exterior D x y) p q :=
  ⟨to_vertices sphere g o b c,to_edges sphere g o t b c⟩

include sphere in
theorem lock_iff (g : Geometry G) (o : Opened G x y f) (b : Reads D x y p f) :
    let d : G.Dart := ⟨(x,y),o.edge⟩
    Locked G x y f ↔ ∀ q, Vertex.Route (exterior D x y) p q →
      q (left D d) = q (left D d.symm) := by
  intro d
  constructor
  · intro k q w
    obtain ⟨t,c⟩ := project D sphere g o.edge (Vertex.route_proper (b.proper o) w)
    exact (c.stalled t g).mpr (k _ (to_edges sphere g o t b c w))
  intro k h w
  have t := preserved o w
  obtain ⟨q,c⟩ := integrate D sphere g t
  exact (c.stalled t g).mp (k _ (to_vertices sphere g o b c w))

end
end FourColor.Augment.Local.Port.Dual
