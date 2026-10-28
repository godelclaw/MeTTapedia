import MettapediaFourColor.FacialHoleMobility

/-!
# Joint fields after a facial-hole exchange

A unique neighbour colour can be moved into the hole while that neighbour
is erased. Every other vertex keeps its value in the same complete partial
field. The supplied five- and six-star laws either restore the whole graph
or carry out this exchange after at most one physical component switch.

No strict reduction, family coverage, or termination claim is made here.
-/

namespace FourColor.FacialHoleExchange

open Color SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

abbrev Deleted (G : SimpleGraph V) (hole : V) := G.induce {v | v ≠ hole}

noncomputable section

/-- Exchange the hole with one actual neighbour. All retained values
come from the same old field; the exterior is not chosen independently. -/
def exchange {hole : V} (C : (Deleted G hole).Coloring Color)
    (next : {v : V // v ≠ hole})
    (unique : ∀ v : {v : V // v ≠ hole}, G.Adj hole v → C v = C next → v = next) :
    (Deleted G next.val).Coloring Color :=
  .mk (fun v => if h : v.val = hole then C next else C ⟨v.val,h⟩) (by
    intro u v edge
    by_cases hu : u.val = hole <;> by_cases hv : v.val = hole
    · exact False.elim (edge.ne (Subtype.ext (hu.trans hv.symm)))
    · have distinct : C next ≠ C ⟨v.val,hv⟩ := by
        intro same
        have adjacent : G.Adj hole v.val := by
          simpa only [hu] using (show G.Adj u.val v.val from edge)
        have equal := unique ⟨v.val,hv⟩ adjacent same.symm
        exact v.property (congrArg Subtype.val equal)
      simpa only [dite_eq_left hu,dite_eq_right hv] using distinct
    · have distinct : C ⟨u.val,hu⟩ ≠ C next := by
        intro same
        have adjacent : G.Adj hole u.val := by
          simpa only [hv] using (show G.Adj v.val u.val from edge.symm)
        have equal := unique ⟨u.val,hu⟩ adjacent same
        exact u.property (congrArg Subtype.val equal)
      simpa only [dite_eq_right hu,dite_eq_left hv] using distinct
    · simpa only [dite_eq_right hu,dite_eq_right hv] using
        C.valid (show (Deleted G hole).Adj ⟨u.val,hu⟩ ⟨v.val,hv⟩ from edge))

theorem exchange_hole {hole : V} (C : (Deleted G hole).Coloring Color)
    (next : {v : V // v ≠ hole}) (unique) :
    exchange C next unique ⟨hole,next.property.symm⟩ = C next := by
  change (if h : hole = hole then C next else C ⟨hole,h⟩) = C next
  exact dite_eq_left rfl

theorem exchange_retains {hole : V} (C : (Deleted G hole).Coloring Color)
    (next : {v : V // v ≠ hole}) (unique) (v : V)
    (old : v ≠ hole) (kept : v ≠ next.val) :
    exchange C next unique ⟨v,kept⟩ = C ⟨v,old⟩ := by
  change (if h : v = hole then C next else C ⟨v,h⟩) = C ⟨v,old⟩
  exact dite_eq_right old

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Complete cyclic geometry, supplied independently of a colouring. -/
structure Star (data : Data G) (n : ℕ) [NeZero n] where
  centre : V
  port : Fin n → {v : V // v ≠ centre}
  injective : Function.Injective port
  edge : ∀ i, G.Adj centre (port i)
  cover : ∀ v, G.Adj centre v → ∃ i, (port i).val = v
  turn : ∀ i, data.vertexRotation ⟨(centre,port i),edge i⟩ =
    ⟨(centre,port (i+1)),edge (i+1)⟩

namespace Star

variable {data : Data G} {n : ℕ} [NeZero n] (s : Star data n)

abbrev Graph := Deleted G s.centre

def collar : FacialComponentBoundary.Collar s.Graph data n where
  centre := s.centre
  read := ⟨Subtype.val,fun h => h⟩
  read_injective := Subtype.val_injective
  outside v := v.property
  port := s.port
  port_injective := s.injective
  edge := s.edge
  turn i j equal := by
    have next : i+1 = j := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_one',Nat.add_mod_mod,equal,
        Nat.mod_eq_of_lt j.isLt]
    change data.vertexRotation ⟨(s.centre,s.port i),s.edge i⟩ =
      ⟨(s.centre,s.port j),s.edge j⟩
    simpa only [next] using s.turn i

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem ring (tri : ∀ d : G.Dart, data.vertexRotation
    (data.vertexRotation (data.vertexRotation d.symm).symm).symm = d) (i : Fin n) :
    s.Graph.Adj (s.port i) (s.port (i+1)) := by
  let d : G.Dart := ⟨(s.centre,s.port i),s.edge i⟩
  have equal := congrArg (fun e : G.Dart => e.fst) (tri d.symm)
  simp only [Dart.symm_symm,data.vertexRotation_fst] at equal
  change (data.vertexRotation (data.vertexRotation d).symm).snd = d.snd at equal
  have edge := (data.vertexRotation (data.vertexRotation d).symm).adj
  rw [data.vertexRotation_fst,equal] at edge
  have adjacent := edge.symm
  change G.Adj (s.port i) (data.vertexRotation
    (⟨(s.centre,s.port i),s.edge i⟩ : G.Dart)).snd at adjacent
  rw [s.turn i] at adjacent
  exact adjacent

def Closes (C : s.Graph.Coloring Color) : Prop :=
  ∃ whole : G.Coloring Color, ∀ v : {v : V // v ≠ s.centre}, whole v = C v

/-- The outcome retains the complete switched field and every unaffected
vertex, even though the identity of the one deleted vertex changes. -/
def Reaches (targets : Finset (Fin n)) (C : s.Graph.Coloring Color) : Prop :=
  s.Closes C ∨ ∃ j ∈ targets, ∃ D : (Deleted G (s.port j).val).Coloring Color,
    D ⟨s.centre,(s.port j).property.symm⟩ = C (s.port j) ∧
      ∀ v (old : v ≠ s.centre) (kept : v ≠ (s.port j).val),
        D ⟨v,kept⟩ = C ⟨v,old⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem restore (C : s.Graph.Coloring Color) (c : Color)
    (missing : ∀ i, c ≠ C (s.port i)) : s.Closes C := by
  classical
  let whole : G.Coloring Color := .mk
    (fun v => if h : v = s.centre then c else C ⟨v,h⟩) (by
      intro u v edge
      by_cases hu : u = s.centre <;> by_cases hv : v = s.centre
      · exact False.elim (edge.ne (hu.trans hv.symm))
      · obtain ⟨i,hi⟩ := s.cover v (hu ▸ edge)
        have same : (⟨v,hv⟩ : {v : V // v ≠ s.centre}) = s.port i :=
          Subtype.ext hi.symm
        simpa only [dite_eq_left hu,dite_eq_right hv,same] using missing i
      · obtain ⟨i,hi⟩ := s.cover u (hv ▸ edge.symm)
        have same : (⟨u,hu⟩ : {v : V // v ≠ s.centre}) = s.port i :=
          Subtype.ext hi.symm
        simpa only [dite_eq_right hu,dite_eq_left hv,same] using (missing i).symm
      · simpa only [dite_eq_right hu,dite_eq_right hv] using
          C.valid (show s.Graph.Adj ⟨u,hu⟩ ⟨v,hv⟩ from edge))
  exact ⟨whole,fun v => dite_eq_right v.property⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem consume (targets : Finset (Fin n)) (C : s.Graph.Coloring Color)
    (exit : FacialHoleMobility.Exit targets (fun i => C (s.port i))) :
    s.Reaches targets C := by
  classical
  rcases exit with ⟨c,missing⟩ | ⟨j,mem,unique⟩
  · exact Or.inl (s.restore C c missing)
  · have one : ∀ v : {v : V // v ≠ s.centre},
        G.Adj s.centre v → C v = C (s.port j) → v = s.port j := by
      intro v adjacent equal
      obtain ⟨i,hi⟩ := s.cover v adjacent
      have same : v = s.port i := Subtype.ext hi.symm
      exact same.trans (congrArg s.port (unique i (by simpa only [same] using equal)))
    exact Or.inr ⟨j,mem,exchange C (s.port j) one,
      exchange_hole C (s.port j) one,exchange_retains C (s.port j) one⟩

end Star

theorem five {data : Data G} (s : Star data 5)
    (tri : ExceptionalOverlap.Triangular data) (cyclic : data.IsVertexwiseCyclic)
    (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (C : s.Graph.Coloring Color) :
    ∃ D : s.Graph.Coloring Color, ∃ h : History C D,
      h.length ≤ 1 ∧ s.Reaches {0} D := by
  obtain ⟨D,h,length,exit⟩ :=
    FacialHoleMobility.five s.collar cyclic connected planar (s.ring tri) C
  exact ⟨D,h,length,s.consume {0} D exit⟩

theorem six {data : Data G} (s : Star data 6)
    (tri : ExceptionalOverlap.Triangular data) (cyclic : data.IsVertexwiseCyclic)
    (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (C : s.Graph.Coloring Color) :
    ∃ D : s.Graph.Coloring Color, ∃ h : History C D,
      h.length ≤ 1 ∧ s.Reaches {0,1} D := by
  obtain ⟨D,h,length,exit⟩ :=
    FacialHoleMobility.six s.collar cyclic connected planar (s.ring tri) C
  exact ⟨D,h,length,s.consume {0,1} D exit⟩

end
end FourColor.FacialHoleExchange
