import MettapediaFourColor.TriangleFrontReconstruction

/-!
# Reading a triangle front from adjacency alone

A visit uses two distinct signals in the current neighbourhood. Visits
may be repeated in any order. An unsuccessful sweep makes no negative
claim unless it derives a clash on an actual edge.
-/
namespace FourColor.TriangleFront.Sweep
open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
  (T : Seed G S) (star : V → List V)

abbrev State (V : Type*) := List (V × Fin 3)

def initial : State V := [(T.vertex 0,0),(T.vertex 1,1),(T.vertex 2,2)]

def next (seen : List (Fin 3)) : Option (Fin 3) :=
  if 0 ∈ seen ∧ 1 ∈ seen then some 2 else
  if 0 ∈ seen ∧ 2 ∈ seen then some 1 else
  if 1 ∈ seen ∧ 2 ∈ seen then some 0 else none

def visit (S : Finset V) (r : State V) (v : V) : State V :=
  if v ∈ S ∨ (r.lookup v).isSome then r else
  match next ((star v).filterMap (fun x => r.lookup x)) with
  | none => r
  | some i => (v,i) :: r

def run (visits : List V) : State V := visits.foldl (visit star S) (initial T)

def Sound (r : State V) : Prop := ∀ v i, (v,i) ∈ r → Signal T v i

omit [DecidableEq V] in
private theorem initial_sound : Sound T (initial T) := by
  intro v i member
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member
  rcases member with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact .start _

theorem read_lookup {r : State V} (valid : Sound T r) {v i} (eq : r.lookup v = some i) :
    Signal T v i := by
  apply valid
  clear valid
  induction r with
  | nil => contradiction
  | cons pair tail ih =>
    obtain ⟨x,j⟩ := pair
    by_cases same : v = x
    · subst x
      simp [List.lookup] at eq
      simp [eq]
    · have off : (v == x) = false := beq_eq_false_iff_ne.mpr same
      simp only [List.lookup,off] at eq
      exact List.mem_cons_of_mem _ (ih eq)

private theorem next_spec {seen : List (Fin 3)} {k} (eq : next seen = some k) :
    ∃ i j : Fin 3, i ∈ seen ∧ j ∈ seen ∧ i ≠ j ∧ k ≠ i ∧ k ≠ j := by
  unfold next at eq
  split_ifs at eq with h j l
  · cases eq
    exact ⟨0,1,h.1,h.2,by decide,by decide,by decide⟩
  · cases eq
    exact ⟨0,2,j.1,j.2,by decide,by decide,by decide⟩
  · cases eq
    exact ⟨1,2,l.1,l.2,by decide,by decide,by decide⟩

variable (edges : ∀ v x, x ∈ star v → G.Adj v x)
include edges

private theorem visit_sound {r : State V} (valid : Sound T r) (v : V) :
    Sound T (visit star S r v) := by
  unfold visit
  split
  · exact valid
  next outside =>
    split
    · exact valid
    next k eq =>
      intro w i member
      rcases List.mem_cons.mp member with pair | old
      · rcases Prod.mk.inj pair with ⟨rfl,rfl⟩
        obtain ⟨a,b,ha,hb,ab,ka,kb⟩ := next_spec eq
        obtain ⟨x,edgeX,ex⟩ := List.mem_filterMap.mp ha
        obtain ⟨y,edgeY,ey⟩ := List.mem_filterMap.mp hb
        exact .cross (fun h => outside (Or.inl h)) (edges _ _ edgeX) (edges _ _ edgeY)
          (read_lookup T valid ex) (read_lookup T valid ey) ab ka kb
      · exact valid _ _ old

theorem sound (visits : List V) : Sound T (run T star visits) := by
  have aux (l : List V) (r : State V) (valid : Sound T r) :
      Sound T (l.foldl (visit star S) r) := by
    induction l generalizing r with
    | nil => exact valid
    | cons v l ih => exact ih _ (visit_sound T star edges valid v)
  exact aux visits _ (initial_sound T)

variable (visits : List V)
local notation "sweep" => run T star visits

theorem collision (x y : V) (edge : G.Adj x y)
    (same : ∃ i, (sweep).lookup x = some i ∧ (sweep).lookup y = some i) : Clash T := by
  obtain ⟨i,a,b⟩ := same
  have valid := sound T star edges visits
  exact ⟨x,y,i,edge,read_lookup T valid a,read_lookup T valid b⟩

theorem complete
    (cover : ∀ v, v ∉ S → ((sweep).lookup v).isSome = true)
    (test : ∀ v w, v ∉ S → w ∉ S → G.Adj v w → (sweep).lookup v ≠ (sweep).lookup w) :
    (¬ Clash T) ∧ (¬ Residue T) ∧ ∀ v, v ∉ S → Lit T v := by
  let c (v : V) := ((sweep).lookup v).getD 0
  have value (v : V) (h : v ∉ S) : (sweep).lookup v = some (c v) := by
    have present := cover v h
    unfold c
    cases h : (sweep).lookup v with
    | none => rw [h] at present; contradiction
    | some i => rfl
  have lit (v : V) (h : v ∉ S) : Lit T v :=
    ⟨c v,read_lookup T (sound T star edges visits) (value v h)⟩
  have proper (x y) (hx : x ∉ S) (hy : y ∉ S) (e : G.Adj x y) : c x ≠ c y := by
    intro eq
    apply test x y hx hy e
    rw [value x hx,value y hy,eq]
  refine ⟨?_,?_,lit⟩
  · rintro ⟨x,y,i,e,a,b⟩
    exact proper x y (signal_kept T a) (signal_kept T b) e
      ((forced T c proper a).trans (forced T c proper b).symm)
  · rintro ⟨A,⟨v,hv⟩,dark,_⟩
    exact (dark v hv).2 (lit v (dark v hv).1)

end FourColor.TriangleFront.Sweep
