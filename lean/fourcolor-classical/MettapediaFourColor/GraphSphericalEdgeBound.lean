import MettapediaFourColor.GraphTriangulationEuler

/-!
# The edge budget of a spherical simple graph

Three distinct successive darts in every face give the usual planar edge
bound. The statement concerns arbitrary cyclic rotations of the supplied
graph, so changing an embedding cannot evade the bound.
-/

namespace FourColor.GraphSphericalEdgeBound

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open SimpleGraphBridge

noncomputable section

private def step {D : Type*} (f : Perm D) (i : Fin 3) (x : D) : D :=
  if i = 0 then x else if i = 1 then f x else f (f x)

/-- Every orbit contains three distinct points when periods one and two
are excluded. All three injections use the same orbit representative. -/
theorem three_cycles_le {D : Type*} [Finite D] (f : Perm D)
    (one : ∀ x, f x ≠ x) (two : ∀ x, f (f x) ≠ x) :
    3 * cycleCount f ≤ Nat.card D := by
  classical
  let Q := Quotient (SameCycle.setoid f)
  let : Fintype D := Fintype.ofFinite D
  let : Fintype Q := Fintype.ofFinite Q
  let entry : Fin 3 × Q → D := fun p => step f p.1 p.2.out
  have move (x : D) :
      (Quotient.mk (SameCycle.setoid f) (f x) : Q) = Quotient.mk _ x :=
    Quotient.sound (SameCycle.refl f x).apply_left
  have project (i : Fin 3) (q : Q) :
      (Quotient.mk (SameCycle.setoid f) (entry (i,q)) : Q) = q := by
    fin_cases i <;> simp [entry, step, move]
  have injective : Function.Injective entry := by
    rintro ⟨i,q⟩ ⟨j,r⟩ same
    have qr : q = r := by
      simpa only [project] using
        congrArg (fun x => (Quotient.mk (SameCycle.setoid f) x : Q)) same
    subst r
    have consecutive : f q.out ≠ f (f q.out) :=
      fun h => one q.out (f.injective h).symm
    have ij : i = j := by
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (one q.out same.symm)
      · exact False.elim (two q.out same.symm)
      · exact False.elim (one q.out same)
      · rfl
      · exact False.elim (consecutive same)
      · exact False.elim (two q.out same)
      · exact False.elim (consecutive same.symm)
      · rfl
    exact Prod.ext ij rfl
  have lower := Fintype.card_le_of_injective entry injective
  change 3 * Nat.card Q ≤ Nat.card D
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.card_eq_fintype_card] using lower

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A two-step facial return would fix a nontrivial vertex rotation. -/
theorem face_two_ne (data : Data G) (cyclic : data.IsVertexwiseCyclic)
    (other : ∀ d : G.Dart, ∃ e : G.Dart, e.fst = d.fst ∧ e ≠ d)
    (d : G.Dart) :
    (rotationHypermap data).face ((rotationHypermap data).face d) ≠ d := by
  let H := rotationHypermap data
  have rotation_ne (a : G.Dart) : data.vertexRotation a ≠ a := by
    obtain ⟨b,hb,ne⟩ := other a
    exact (cyclic a.fst).apply_ne ⟨a,rfl,b,hb,ne.symm⟩ rfl
  have facial_fst (a : G.Dart) : (H.face a).fst = a.snd :=
    data.vertexRotation_fst a.symm
  intro back
  have last : (H.face d).snd = d.fst := by
    have same := congrArg (fun a : G.Dart => a.fst) back
    rwa [facial_fst] at same
  have opposite : H.face d = d.symm := by
    apply SimpleGraph.Dart.ext
    exact Prod.ext (facial_fst d) last
  exact rotation_ne d.symm opposite

/-- Connected spherical simple graphs with nontrivial outgoing fibers
have at most three times as many edges as vertices, less six. -/
theorem dart_budget [Nontrivial V] (data : Data G) (cyclic : data.IsVertexwiseCyclic)
    (connected : G.Connected)
    (other : ∀ d : G.Dart, ∃ e : G.Dart, e.fst = d.fst ∧ e ≠ d)
    (planar : (rotationHypermap data).Planar) :
    Nat.card G.Dart + 12 ≤ 6 * Nat.card V := by
  let H := rotationHypermap data
  have plain : H.Plain :=
    ⟨fun d => d.symm_symm,fun d => d.symm_ne⟩
  have faces : 3 * cycleCount H.face ≤ Nat.card G.Dart :=
    three_cycles_le H.face
      (PlanarGraphBoundaryClosure.face_ne H (rotationHypermap_edge data)
        (rotationHypermap_node_fst data))
      (face_two_ne data cyclic other)
  have nodes := GraphDiskEuler.node_count data cyclic
    (GraphTriangulationEuler.covered connected)
  have components : H.compCount = 1 := GraphDiskEuler.connected data cyclic connected
  have edges := plain.card_eq
  have equation := H.evenGenus
  change H.genus = 0 at planar
  change 2 * H.compCount + Nat.card G.Dart =
    2 * H.genus + (cycleCount H.edge + (cycleCount H.node + cycleCount H.face)) at equation
  rw [components,planar,nodes] at equation
  omega

end
end FourColor.GraphSphericalEdgeBound
