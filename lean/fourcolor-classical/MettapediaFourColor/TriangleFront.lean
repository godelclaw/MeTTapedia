import MettapediaFourColor.IndependentThreeColourExtension
import MettapediaFourColor.TriangleColourPropagation
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Propagation across a retained triangulated region

Reserve an independent set for the fourth colour. Any retained triangle
names the other three colours. Two neighbours carrying distinct names
determine a third, even when they came from different parts of the map.
All derivations refer to the same triangle. A clash rules out the entire
choice of reserved sites, including all permutations of the three names.

At saturation every unreached vertex sees at most one name on the front.
Consequently any forest beyond the front can be filled. More generally
one may peel a vertex with two remaining neighbours if it misses the front.
-/

namespace FourColor.TriangleFront
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {S : Finset V}

/-- Only the ordered seed and the support of colour four are chosen. -/
structure Seed (G : SimpleGraph V) (S : Finset V) where
  vertex : Fin 3 → V
  kept : ∀ i, vertex i ∉ S
  triangle : ∀ i j, i ≠ j → G.Adj (vertex i) (vertex j)

variable (T : Seed G S)

inductive Signal : V → Fin 3 → Prop
  | start (i) : Signal (T.vertex i) i
  | cross {v x y i j k} : v ∉ S → G.Adj v x → G.Adj v y →
      Signal x i → Signal y j → i ≠ j → k ≠ i → k ≠ j → Signal v k

def Lit (v : V) : Prop := ∃ i, Signal T v i

def Clash : Prop := ∃ v w i, G.Adj v w ∧ Signal T v i ∧ Signal T w i

theorem signal_kept {v i} (h : Signal T v i) : v ∉ S := by
  cases h with
  | start i => exact T.kept i
  | cross kept _ _ _ _ _ _ _ => exact kept

/-- Two distinct values leave exactly the third one available. -/
private theorem third : ∀ a b : Fin 3, a ≠ b → ∃ k : Fin 3, k ≠ a ∧ k ≠ b := by
  decide +kernel

/-- Every realization agrees with every derivation up to the seed permutation. -/
theorem forced (c : V → Fin 3)
    (proper : ∀ x y, x ∉ S → y ∉ S → G.Adj x y → c x ≠ c y)
    {v i} (h : Signal T v i) : c v = c (T.vertex i) := by
  have distinct (a b) (ne : a ≠ b) :=
    proper _ _ (T.kept a) (T.kept b) (T.triangle a b ne)
  induction h with
  | start => rfl
  | @cross v x y a b k kept vx vy hx hy ab ka kb ix iy =>
    apply TriangleColourPropagation.third_unique _ _ _ _ (distinct a b ab)
    · rw [← ix]
      exact proper v x kept (signal_kept T hx) vx
    · rw [← iy]
      exact proper v y kept (signal_kept T hy) vy
    · exact distinct k a ka
    · exact distinct k b kb

/-- Enlarging the retained graph cannot cure an existing clash. -/
theorem excludes (bad : Clash T) {U : Finset V} (subset : U ⊆ S) :
    ¬ (G.induce (↑U : Set V)ᶜ).Colorable 3 := by
  classical
  rintro ⟨C⟩
  let c (v : V) : Fin 3 := if h : v ∈ U then 0 else C ⟨v,h⟩
  have proper (x y) (hx : x ∉ S) (hy : y ∉ S) (e : G.Adj x y) : c x ≠ c y := by
    have ax : x ∉ U := fun h => hx (subset h)
    have ay : y ∉ U := fun h => hy (subset h)
    simp only [c,dite_eq_right ax,dite_eq_right ay]
    exact C.valid (show (G.induce (↑U : Set V)ᶜ).Adj ⟨x,ax⟩ ⟨y,ay⟩ from e)
  obtain ⟨x,y,i,xy,hx,hy⟩ := bad
  exact proper x y (signal_kept T hx) (signal_kept T hy) xy
    ((forced T c proper hx).trans (forced T c proper hy).symm)

private theorem covers_other {v i} (h : Signal T v i) (j : Fin 3) (ne : j ≠ i) :
    ∃ w, G.Adj v w ∧ Signal T w j := by
  cases h with
  | start i => exact ⟨_,T.triangle i j ne.symm,.start j⟩
  | @cross _ x y a b _ _ vx vy hx hy ab ka kb =>
    by_cases eq : j = a
    · exact ⟨x,vx,eq ▸ hx⟩
    · have eq' : j = b := by
        by_contra off
        exact ne (TriangleColourPropagation.third_unique _ _ _ _ ab eq off ka kb)
      exact ⟨y,vy,eq' ▸ hy⟩

theorem unique (safe : ¬ Clash T) {v i j} (hi : Signal T v i) (hj : Signal T v j) :
    i = j := by
  by_contra ne
  obtain ⟨w,e,s⟩ := covers_other T hj i ne
  exact safe ⟨v,w,i,e,hi,s⟩

theorem one_contact {v x y i j} (kept : v ∉ S) (dark : ¬ Lit T v)
    (vx : G.Adj v x) (vy : G.Adj v y) (hx : Signal T x i) (hy : Signal T y j) :
    i = j := by
  by_contra ne
  obtain ⟨k,ki,kj⟩ := third i j ne
  exact dark ⟨k,.cross kept vx vy hx hy ne ki kj⟩

/-- Three distinct contacts, with at most one outside the remaining set. -/
def Crowded (A : Finset V) (x : V) : Prop :=
  ∃ f : Fin 3 → V, Function.Injective f ∧
    (∀ i, G.Adj x (f i) ∧ (f i ∈ A ∨ Lit T (f i))) ∧
    ∀ i j, i ≠ j → f i ∈ A ∨ f j ∈ A

/-- This residual has minimum internal degree at least two. A two-valent
vertex in it must also touch the reached region. -/
def Residue : Prop :=
  ∃ A : Finset V, A.Nonempty ∧ (∀ x ∈ A, x ∉ S ∧ ¬ Lit T x) ∧ ∀ x ∈ A, Crowded T A x

private theorem available (A : Finset V) (x : V) (kept : x ∉ S) (dark : ¬ Lit T x)
    (low : ¬ Crowded T A x) (c : V → Fin 3)
    (agrees : ∀ v, Lit T v → Signal T v (c v)) :
    ∃ k : Fin 3, ∀ y, G.Adj x y → y ∈ A ∨ Lit T y → k ≠ c y := by
  by_contra! h
  choose f adj live value using h
  apply low
  refine ⟨f,fun i j eq => (value i).trans ((congrArg c eq).trans (value j).symm),
    fun i => ⟨adj i,live i⟩,?_⟩
  intro i j ne
  by_contra! off
  have eq := one_contact T kept dark (adj i) (adj j)
    (agrees _ ((live i).resolve_left off.1)) (agrees _ ((live j).resolve_left off.2))
  exact ne ((value i).trans (eq.trans (value j).symm))

private theorem extend (safe : ¬ Clash T) (small : ¬ Residue T)
    (A : Finset V) (dark : ∀ x ∈ A, x ∉ S ∧ ¬ Lit T x) :
    ∃ c : V → Fin 3, (∀ v, Lit T v → Signal T v (c v)) ∧
      ∀ x y, x ∈ A ∨ Lit T x → y ∈ A ∨ Lit T y → G.Adj x y → c x ≠ c y := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | nonempty
    · let c (v : V) := if h : Lit T v then h.choose else (0 : Fin 3)
      have agrees (v : V) (h : Lit T v) : Signal T v (c v) := by
        simpa only [c,dite_eq_left h] using h.choose_spec
      refine ⟨c,agrees,?_⟩
      simp only [Finset.notMem_empty,false_or]
      intro x y hx hy e eq
      exact safe ⟨x,y,c x,e,agrees x hx,eq.symm ▸ agrees y hy⟩
    have low : ∃ v ∈ A, ¬ Crowded T A v := by
      by_contra! bad
      exact small ⟨A,nonempty,dark,bad⟩
    obtain ⟨v,hv,limit⟩ := low
    obtain ⟨c,agrees,proper⟩ := ih (A.erase v) (Finset.erase_ssubset hv)
      (fun x hx => dark x (Finset.mem_of_mem_erase hx))
    obtain ⟨k,free⟩ := available T A v (dark v hv).1 (dark v hv).2 limit c agrees
    refine ⟨fun x => if x = v then k else c x,?_,?_⟩
    · intro x lit
      have ne : x ≠ v := fun eq => (dark v hv).2 (eq ▸ lit)
      simpa only [ite_eq_right ne] using agrees x lit
    intro x y hx hy edge
    by_cases ex : x = v
    · subst x
      simpa only [ite_true,ite_eq_right edge.ne.symm] using free y edge hy
    by_cases ey : y = v
    · subst y
      simpa only [ite_true,ite_eq_right edge.ne] using (free x edge.symm hx).symm
    simp only [ite_eq_right ex,ite_eq_right ey]
    exact proper x y (hx.imp_left (fun h => Finset.mem_erase.mpr ⟨ex,h⟩))
      (hy.imp_left (fun h => Finset.mem_erase.mpr ⟨ey,h⟩)) edge

variable [Finite V]

theorem retained (safe : ¬ Clash T) (small : ¬ Residue T) :
    (G.induce (↑S : Set V)ᶜ).Colorable 3 := by
  classical
  let := Fintype.ofFinite V
  let A := Finset.univ.filter (fun v => v ∉ S ∧ ¬ Lit T v)
  obtain ⟨c,_,proper⟩ := extend T safe small A (fun x hx => (Finset.mem_filter.mp hx).2)
  have covers (x : ↥(↑S : Set V)ᶜ) : x.val ∈ A ∨ Lit T x.val := by
    by_cases h : Lit T x.val
    · exact Or.inr h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property,h⟩)
  exact ⟨.mk (fun x => c x.val) (fun {x y} e => proper _ _ (covers x) (covers y) e)⟩

theorem exact_test (small : ¬ Residue T) :
    (G.induce (↑S : Set V)ᶜ).Colorable 3 ↔ ¬ Clash T :=
  ⟨fun good bad => excludes T bad (Finset.Subset.refl S) good,fun safe => retained T safe small⟩

/-- A purely geometric part of the propagation. Both ends of an already
reached edge supply the next triangle, regardless of its orientation. -/
inductive Reached : V → Prop
  | start (i) : Reached (T.vertex i)
  | cross {v x y} : v ∉ S → G.Adj v x → G.Adj v y → G.Adj x y →
      Reached x → Reached y → Reached v

omit [Finite V] in
theorem lit_of_reached (safe : ¬ Clash T) {x} (step : Reached T x) : Lit T x := by
  induction step with
  | start i => exact ⟨i,.start i⟩
  | @cross v x y kept vx vy xy _ _ a b =>
    obtain ⟨i,hx⟩ := a
    obtain ⟨j,hy⟩ := b
    have ne : i ≠ j := fun eq => safe ⟨x,y,j,xy,eq ▸ hx,hy⟩
    obtain ⟨k,ki,kj⟩ := third i j ne
    exact ⟨k,.cross kept vx vy hx hy ne ki kj⟩

private theorem forest_leaf [Nonempty V] (forest : G.IsAcyclic) :
    ∃ v, ∀ a b, G.Adj v a → G.Adj v b → a = b := by
  classical
  obtain ⟨u,v,p,path,longest⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have only (w : V) (adj : G.Adj u w) : w = p.snd := by
    apply forest.eq_snd_of_adj_start path adj
    have : ¬(p.cons adj.symm).IsPath := by grind [SimpleGraph.Walk.length_cons]
    grind [path.cons]
  exact ⟨u,fun a b ea eb => (only a ea).trans (only b eb).symm⟩

/-- It suffices to check a forest on the complement of triangle growth,
without computing the colour-dependent part of the propagation. -/
theorem forest_boundary (safe : ¬ Clash T)
    (forest : (G.induce {v | v ∉ S ∧ ¬ Reached T v}).IsAcyclic) : ¬ Residue T := by
  classical
  rintro ⟨A,nonempty,dark,dense⟩
  let link : ↥A ↪ {v | v ∉ S ∧ ¬ Reached T v} :=
    ⟨fun v => ⟨v.val,(dark v v.property).1,
      fun h => (dark v v.property).2 (lit_of_reached T safe h)⟩,
      fun _ _ e => Subtype.ext (congrArg (fun x : {v | v ∉ S ∧ ¬ Reached T v} => x.val) e)⟩
  have sparse : (G.induce (↑A : Set V)).IsAcyclic := forest.of_comap link
  have : Nonempty ↥A := nonempty.to_subtype
  obtain ⟨v,leaf⟩ := forest_leaf sparse
  obtain ⟨f,inj,edge,inside⟩ := dense v v.property
  have together (i j : Fin 3) (a : f i ∈ A) (b : f j ∈ A) : i = j :=
    inj (congrArg Subtype.val (leaf ⟨f i,a⟩ ⟨f j,b⟩ (edge i).1 (edge j).1))
  have p := inside 0 1 (by decide)
  have q := inside 1 2 (by decide)
  have r := inside 0 2 (by decide)
  by_cases a : f 0 ∈ A
  · rcases q with b | b
    · exact (by decide : (0 : Fin 3) ≠ 1) (together 0 1 a b)
    · exact (by decide : (0 : Fin 3) ≠ 2) (together 0 2 a b)
  exact (by decide : (1 : Fin 3) ≠ 2) (together 1 2 (p.resolve_left a) (r.resolve_left a))

theorem forest_test (forest : (G.induce {v | v ∉ S ∧ ¬ Reached T v}).IsAcyclic) :
    (G.induce (↑S : Set V)ᶜ).Colorable 3 ↔ ¬ Clash T :=
  ⟨fun good bad => excludes T bad (Finset.Subset.refl S) good,
   fun safe => retained T safe (forest_boundary T safe forest)⟩

end FourColor.TriangleFront
