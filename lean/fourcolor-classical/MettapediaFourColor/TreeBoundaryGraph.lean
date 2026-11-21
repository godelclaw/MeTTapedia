import MettapediaFourColor.TreeBoundaryRepair
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Actual tree graphs and their complete boundary observations

The recursive fields colour every edge of the actual tree graph and avoid
every listed outside observation. The three-branch junction has no omitted
internal edges. These interpretation laws connect the forced-colour
argument to actual embedded occurrences.
-/
namespace FourColor.TreeBoundaryGraph
open SimpleGraph TreeBoundaryRepair

instance vertexFintype : (t : Shape) → Fintype (Vertex t)
  | .leaf => inferInstanceAs (Fintype Unit)
  | .step t => by
    letI := vertexFintype t
    exact inferInstanceAs (Fintype (Option (Vertex t)))
  | .fork l r => by
    letI := vertexFintype l
    letI := vertexFintype r
    exact inferInstanceAs (Fintype (Option (Vertex l ⊕ Vertex r)))

instance vertexDecidableEq : (t : Shape) → DecidableEq (Vertex t)
  | .leaf => inferInstanceAs (DecidableEq Unit)
  | .step t => by
    letI := vertexDecidableEq t
    exact inferInstanceAs (DecidableEq (Option (Vertex t)))
  | .fork l r => by
    letI := vertexDecidableEq l
    letI := vertexDecidableEq r
    exact inferInstanceAs (DecidableEq (Option (Vertex l ⊕ Vertex r)))

def graph : (t : Shape) → SimpleGraph (Vertex t)
  | .leaf => ⊥
  | .step t => {
      Adj := fun v w => match v,w with
        | none,none => False
        | none,some x | some x,none => x = root t
        | some x,some y => (graph t).Adj x y
      symm := ⟨by
        rintro (_ | x) (_ | y) edge
        · exact edge
        · exact edge
        · exact edge
        · exact (graph t).adj_symm edge⟩
      loopless := ⟨by
        rintro (_ | x) edge
        · exact edge
        · exact (graph t).loopless.irrefl x edge⟩ }
  | .fork l r => {
      Adj := fun v w => match v,w with
        | none,none => False
        | none,some (.inl x) | some (.inl x),none => x = root l
        | none,some (.inr x) | some (.inr x),none => x = root r
        | some (.inl x),some (.inl y) => (graph l).Adj x y
        | some (.inr x),some (.inr y) => (graph r).Adj x y
        | _,_ => False
      symm := ⟨by
        rintro (_ | (x | x)) (_ | (y | y)) edge
        all_goals first | exact edge | exact (graph l).adj_symm edge |
          exact (graph r).adj_symm edge⟩
      loopless := ⟨by
        rintro (_ | (x | x)) edge
        · exact edge
        · exact (graph l).loopless.irrefl x edge
        · exact (graph r).loopless.irrefl x edge⟩ }

instance graphDecidableRel : (t : Shape) → DecidableRel (graph t).Adj
  | .leaf => inferInstanceAs (DecidableRel (⊥ : SimpleGraph Unit).Adj)
  | .step t => by
    letI := graphDecidableRel t
    rintro (_ | x) (_ | y) <;> dsimp only [graph] <;> infer_instance
  | .fork l r => by
    letI := graphDecidableRel l
    letI := graphDecidableRel r
    rintro (_ | (x | x)) (_ | (y | y)) <;> dsimp only [graph] <;> infer_instance

def ports {X : Type*} : (t : Shape) → Observation X t → Vertex t → List X
  | .leaf, obs, _ => [obs.1,obs.2]
  | .step _, obs, none => [obs.1]
  | .step t, obs, some x => ports t obs.2 x
  | .fork _ _, _, none => []
  | .fork l _, obs, some (.inl x) => ports l obs.1 x
  | .fork _ r, obs, some (.inr x) => ports r obs.2 x

def observe {X Y : Type*} (value : X → Y) :
    (t : Shape) → Observation X t → Observation Y t
  | .leaf, obs => (value obs.1,value obs.2)
  | .step t, obs => (value obs.1,observe value t obs.2)
  | .fork l r, obs => (observe value l obs.1,observe value r obs.2)

theorem ports_observe {X Y : Type*} (value : X → Y) :
    ∀ (t : Shape) (obs : Observation X t) (v : Vertex t),
      ports t (observe value t obs) v = (ports t obs v).map value := by
  intro t
  induction t with
  | leaf => intros; rfl
  | step t ih =>
    rintro obs (_ | x)
    · rfl
    · exact ih _ _
  | fork l r il ir =>
    rintro obs (_ | (x | x))
    · rfl
    · exact il _ _
    · exact ir _ _

theorem interpretation (hub : Color) : ∀ (t : Shape) (obs : Observation Color t)
    (f : Vertex t → Color), Valid hub t obs f →
      (∀ v, f v ≠ hub) ∧
      (∀ v c, c ∈ ports t obs v → f v ≠ c) ∧
      ∀ v w, (graph t).Adj v w → f v ≠ f w := by
  intro t
  induction t with
  | leaf =>
    intro obs f valid
    refine ⟨fun _ => valid.1,?_,?_⟩
    · intro v c member
      rcases List.mem_cons.mp member with rfl | member
      · exact valid.2.1
      · exact (List.mem_singleton.mp member) ▸ valid.2.2
    · intro v w edge
      exact edge.elim
  | step t ih =>
    intro obs f valid
    obtain ⟨away,avoids,proper⟩ := ih obs.2 (fun v => f (some v)) valid.2.2.2
    refine ⟨?_,?_,?_⟩
    · rintro (_ | v)
      · exact valid.1
      · exact away v
    · rintro (_ | v) c member
      · exact (List.mem_singleton.mp member) ▸ valid.2.1
      · exact avoids v c member
    · rintro (_ | v) (_ | w) edge
      · exact edge.elim
      · exact edge ▸ valid.2.2.1
      · exact (edge ▸ valid.2.2.1).symm
      · exact proper v w edge
  | fork l r il ir =>
    intro obs f valid
    obtain ⟨la,lp,le⟩ := il obs.1 (fun v => f (some (.inl v))) valid.2.2.2.1
    obtain ⟨ra,rp,re⟩ := ir obs.2 (fun v => f (some (.inr v))) valid.2.2.2.2
    refine ⟨?_,?_,?_⟩
    · rintro (_ | (v | v))
      · exact valid.1
      · exact la v
      · exact ra v
    · rintro (_ | (v | v)) c member
      · exact (List.not_mem_nil member).elim
      · exact lp v c member
      · exact rp v c member
    · rintro (_ | (v | v)) (_ | (w | w)) edge
      · exact edge.elim
      · exact edge ▸ valid.2.1
      · exact edge ▸ valid.2.2.1
      · exact (edge ▸ valid.2.1).symm
      · exact le v w edge
      · exact edge.elim
      · exact (edge ▸ valid.2.2.1).symm
      · exact edge.elim
      · exact re v w edge

abbrev Junction (l m r : Shape) := Option (Vertex l ⊕ (Vertex m ⊕ Vertex r))

def junctionGraph (l m r : Shape) : SimpleGraph (Junction l m r) where
  Adj v w := match v,w with
    | none,none => False
    | none,some (.inl x) | some (.inl x),none => x = root l
    | none,some (.inr (.inl x)) | some (.inr (.inl x)),none => x = root m
    | none,some (.inr (.inr x)) | some (.inr (.inr x)),none => x = root r
    | some (.inl x),some (.inl y) => (graph l).Adj x y
    | some (.inr (.inl x)),some (.inr (.inl y)) => (graph m).Adj x y
    | some (.inr (.inr x)),some (.inr (.inr y)) => (graph r).Adj x y
    | _,_ => False
  symm := ⟨by
    rintro (_ | (x | (x | x))) (_ | (y | (y | y))) edge
    all_goals first | exact edge | exact (graph l).adj_symm edge |
      exact (graph m).adj_symm edge | exact (graph r).adj_symm edge⟩
  loopless := ⟨by
    rintro (_ | (x | (x | x))) edge
    · exact edge
    · exact (graph l).loopless.irrefl x edge
    · exact (graph m).loopless.irrefl x edge
    · exact (graph r).loopless.irrefl x edge⟩

instance (l m r : Shape) : DecidableRel (junctionGraph l m r).Adj := by
  rintro (_ | (x | (x | x))) (_ | (y | (y | y))) <;>
    dsimp only [junctionGraph] <;> infer_instance

def junctionPorts {X : Type*} {l m r : Shape} (lo : Observation X l)
    (mo : Observation X m) (ro : Observation X r) : Junction l m r → List X
  | none => []
  | some (.inl x) => ports l lo x
  | some (.inr (.inl x)) => ports m mo x
  | some (.inr (.inr x)) => ports r ro x

theorem junctionPorts_observe {X Y : Type*} (value : X → Y) {l m r : Shape}
    (lo : Observation X l) (mo : Observation X m) (ro : Observation X r)
    (v : Junction l m r) :
    junctionPorts (observe value l lo) (observe value m mo) (observe value r ro) v =
      (junctionPorts lo mo ro v).map value := by
  rcases v with _ | (v | (v | v))
  · rfl
  · exact ports_observe value l lo v
  · exact ports_observe value m mo v
  · exact ports_observe value r ro v

def junctionField {l m r : Shape} (c : Color) (f : Vertex l → Color)
    (g : Vertex m → Color) (k : Vertex r → Color) : Junction l m r → Color :=
  fun v => Option.elim v c (Sum.elim f (Sum.elim g k))

theorem junction_interpretation (hub c : Color) {l m r : Shape}
    (lo : Observation Color l) (mo : Observation Color m) (ro : Observation Color r)
    (f : Vertex l → Color) (g : Vertex m → Color) (k : Vertex r → Color)
    (valid : JunctionValid hub c lo mo ro f g k) :
    let field := junctionField c f g k
    (∀ v, field v ≠ hub) ∧
      (∀ v a, a ∈ junctionPorts lo mo ro v → field v ≠ a) ∧
      ∀ v w, (junctionGraph l m r).Adj v w → field v ≠ field w := by
  obtain ⟨la,lp,le⟩ := interpretation hub l lo f valid.2.1
  obtain ⟨ma,mp,me⟩ := interpretation hub m mo g valid.2.2.1
  obtain ⟨ra,rp,re⟩ := interpretation hub r ro k valid.2.2.2.1
  refine ⟨?_,?_,?_⟩
  · rintro (_ | (v | (v | v)))
    · exact valid.1
    · exact la v
    · exact ma v
    · exact ra v
  · rintro (_ | (v | (v | v))) a member
    · exact (List.not_mem_nil member).elim
    · exact lp v a member
    · exact mp v a member
    · exact rp v a member
  · rintro (_ | (v | (v | v))) (_ | (w | (w | w))) edge
    · exact edge.elim
    · exact edge ▸ valid.2.2.2.2.1
    · exact edge ▸ valid.2.2.2.2.2.1
    · exact edge ▸ valid.2.2.2.2.2.2
    · exact (edge ▸ valid.2.2.2.2.1).symm
    · exact le v w edge
    · exact edge.elim
    · exact edge.elim
    · exact (edge ▸ valid.2.2.2.2.2.1).symm
    · exact edge.elim
    · exact me v w edge
    · exact edge.elim
    · exact (edge ▸ valid.2.2.2.2.2.2).symm
    · exact edge.elim
    · exact edge.elim
    · exact re v w edge

end FourColor.TreeBoundaryGraph
