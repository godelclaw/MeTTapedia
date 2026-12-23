import MettapediaFourColor.LocalGeometric
import Mettapedia.GraphTheory.FourColor.GoertzelV24TwoDefectParity

/-!
# Four free ends at a deleted edge

Keep the original edge names. The deleted edge has value zero and the four
arms keep their values at the surviving ends. The two missing vertices do
not impose conservation. They are never used as junctions for a switch.

At an interior vertex the three nonzero colours are all distinct exactly
when their sum is zero. Summing over the interior forces the same sum on
the two pairs of ports. This sum is the only possible filling colour.
-/
namespace FourColor.Augment.Local.Port
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H : SimpleGraph V} {x y i j u v : V}
  {f h : Sym2 V → Ink} {a : Ink}

def Interior (x y i : V) := i ≠ x ∧ i ≠ y

structure Opened (G : SimpleGraph V) (x y : V) (f : Sym2 V → Ink) : Prop where
  edge : G.Adj x y
  zero : ∀ i j, G.Adj i j → (f s(i,j) = 0 ↔ s(i,j) = s(x,y))
  sum : ∀ i, Interior x y i → ∀ j k l, G.Adj i j → G.Adj i k → G.Adj i l →
    j ≠ k → j ≠ l → k ≠ l → f s(i,j) + (f s(i,k) + f s(i,l)) = 0

theorem entry (s : Single G x y f) : Opened G x y f :=
  ⟨s.edge,s.zero,fun i _ => s.sum i⟩

theorem Opened.live (o : Opened G x y f) (hi : Interior x y i) (e : G.Adj i j) :
    f s(i,j) ≠ 0 := by
  intro z
  exact (Sym2.eq_iff.mp ((o.zero _ _ e).mp z)).elim (fun h => hi.1 h.1) (fun h => hi.2 h.1)

/-- The graph traversed by an exchange. An incident port changes with its
surviving endpoint but cannot join that component to another one. -/
def strand (G : SimpleGraph V) (x y : V) (f : Sym2 V → Ink) (a : Ink) : SimpleGraph V where
  Adj i j := Interior x y i ∧ Interior x y j ∧ G.Adj i j ∧ f s(i,j) ≠ a
  symm := by
    constructor
    intro i j e
    exact ⟨e.2.1,e.1,e.2.2.1.symm,by rw [Sym2.eq_swap]; exact e.2.2.2⟩
  loopless := ⟨fun _ h => h.2.2.1.ne rfl⟩

/-- One complete exchange of the two colours other than a.
The equation is imposed at every surviving incidence. -/
structure Change (G : SimpleGraph V) (x y : V) (f h : Sym2 V → Ink) (a : Ink)
    (root : V) : Prop where
  colour : a ≠ 0
  start : Interior x y root
  gap : h s(x,y) = 0
  read : ∀ i, Interior x y i → ∀ j, G.Adj i j → h s(i,j) =
    if (strand G x y f a).Reachable root i then exchangeInk a (f s(i,j)) else f s(i,j)

def Move (G : SimpleGraph V) (x y : V) (f h : Sym2 V → Ink) :=
  ∃ a root, Change G x y f h a root

def Walk (G : SimpleGraph V) (x y : V) :=
  Relation.ReflTransGen (Move G x y)

theorem one_end (e : G.Adj i j) (n : s(i, j) ≠ s(x, y)) :
    Interior x y i ∨ Interior x y j := by
  by_cases a : Interior x y i
  · exact .inl a
  right
  simp only [Interior,not_and,ne_eq,not_not] at a
  by_cases t : i = x
  · subst i
    exact ⟨e.ne.symm,fun h => n (by rw [h])⟩
  have b := a t
  subst i
  exact ⟨fun h => n (by rw [h,Sym2.eq_swap]),e.ne.symm⟩

theorem Change.opened {r : V} (c : Change G x y f h a r) (o : Opened G x y f) :
    Opened G x y h := by
  refine ⟨o.edge,?_,?_⟩
  · have nz (i j : V) (hi : Interior x y i) (e : G.Adj i j) : h s(i,j) ≠ 0 := by
      rw [c.read i hi j e]
      split
      · exact (show ∀ a b : Ink, b ≠ 0 → exchangeInk a b ≠ 0 by decide +kernel) _ _ (o.live hi e)
      exact o.live hi e
    intro i j e
    refine ⟨fun z => ?_,fun t => t.symm ▸ c.gap⟩
    by_contra n
    exact (one_end e n).elim (fun hi => nz i j hi e z)
      (fun hj => nz j i hj e.symm (by rw [Sym2.eq_swap]; exact z))
  intro i hi j k l ij ik il jk jl kl
  rw [c.read i hi j ij,c.read i hi k ik,c.read i hi l il]
  split
  · rw [← exchange_add,← exchange_add,o.sum i hi j k l ij ik il jk jl kl]
    simp [exchangeInk]
  exact o.sum i hi j k l ij ik il jk jl kl

theorem preserved (o : Opened G x y f) (w : Walk G x y f h) : Opened G x y h := by
  induction w with
  | refl => exact o
  | tail _ step ih =>
    obtain ⟨_,_,c⟩ := step
    exact c.opened ih

variable [Fintype V] [DecidableRel G.Adj]

theorem Opened.proper (o : Opened G x y f) (g : Geometry G)
    (hi : Interior x y i) (e : G.Adj i j) (d : G.Adj i u) (n : j ≠ u) :
    f s(i,j) ≠ f s(i,u) := by
  obtain ⟨k,kj,ku,all⟩ := last_neighbor g e d n
  have ik := (all k).mpr (.inr (.inl rfl))
  have b := o.sum i hi k j u ik e d kj ku n
  intro eq
  rw [eq,ink_twice,add_zero] at b
  exact o.live hi ik b

variable [DecidableEq V]

def amount (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → Ink) (i : V) :=
  vertexKirchhoffSum G (fun e => f e.val) i

theorem amount_at (g : Geometry G) {k l : V} (ij : G.Adj i j)
    (ik : G.Adj i k) (il : G.Adj i l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    amount G f i = f s(i,j) + (f s(i,k) + f s(i,l)) := by
  let r : G.edgeSet := ⟨s(i,j),ij⟩
  let t : G.edgeSet := ⟨s(i,k),ik⟩
  let w : G.edgeSet := ⟨s(i,l),il⟩
  have rt : r ≠ t := fun z => jk (by simpa [r,t,ik.ne] using congrArg Subtype.val z)
  have rw' : r ≠ w := fun z => jl (by simpa [r,w,il.ne] using congrArg Subtype.val z)
  have tw : t ≠ w := fun z => kl (by simpa [t,w,il.ne] using congrArg Subtype.val z)
  have hs : incidentEdgeFinset G i = {r,t,w} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> simp [incidentEdgeFinset,r,t,w]
    rw [incidentEdgeFinset_card_eq_degree,show G.degree i = 3 from
      (degree_instance_independent i _ _).trans (g.cubic i)]
    simp [rt,rw',tw]
  rw [amount,vertexKirchhoffSum,hs,Finset.sum_insert (by simp [rt,rw']),Finset.sum_pair tw]

theorem Opened.interior (o : Opened G x y f) (g : Geometry G) (hi : Interior x y i) :
    amount G f i = 0 := by
  obtain ⟨j,k,l,jk,jl,kl,t⟩ := Finset.card_eq_three.mp
    ((G.card_neighborFinset_eq_degree i).trans
      ((degree_instance_independent i _ _).trans (g.cubic i)))
  have m (z) : G.Adj i z ↔ z ∈ ({j,k,l} : Finset V) := by rw [← mem_neighborFinset,t]
  have ij := (m j).mpr (by simp)
  have ik := (m k).mpr (by simp)
  have il := (m l).mpr (by simp)
  exact (amount_at g ij ik il jk jl kl).trans (o.sum i hi j k l ij ik il jk jl kl)

theorem Opened.parity (o : Opened G x y f) (g : Geometry G) :
    amount G f x = amount G f y := by
  have b : ∑ i ∈ ({x,y} : Finset V), amount G f i = 0 := by
    refine sum_vertexKirchhoffSum_on_boundary_eq_zero (G := G) (fun e => f e.val) _ ?_
    intro i hi
    exact o.interior g (by simpa [Interior] using hi)
  rw [Finset.sum_pair o.edge.ne,ink_zero] at b
  exact b

theorem Opened.split (o : Opened G x y f) (g : Geometry G)
    (xu : G.Adj x u) (xv : G.Adj x v) (yu : y ≠ u) (yv : y ≠ v) (uv : u ≠ v) :
    amount G f x ≠ 0 ↔ f s(x,u) ≠ f s(x,v) := by
  rw [amount_at g o.edge xu xv yu yv uv,(o.zero _ _ o.edge).mpr rfl,zero_add,Ne,ink_zero]

theorem Opened.conserved (o : Opened G x y f) (g : Geometry G) :
    Boundary G f (pin x (amount G f x) + pin y (amount G f x)) := by
  intro i j k l ij ik il jk jl kl
  rw [← amount_at g ij ik il jk jl kl]
  by_cases t : i = x
  · subst i
    simp [pin,o.edge.ne]
  by_cases u : i = y
  · subst i
    simp [pin,o.edge.ne.symm,o.parity g]
  simp [pin,t,u,o.interior g ⟨t,u⟩]

theorem Opened.stalled (o : Opened G x y f) (g : Geometry G) :
    amount G f x = 0 ↔ Single G x y f := by
  constructor
  · intro eq
    refine ⟨o.edge,o.zero,?_⟩
    have c := o.conserved g
    simp only [eq,show ∀ i : V, pin i 0 = 0 from fun i => by funext u; simp [pin],zero_add] at c
    exact c
  intro s
  obtain ⟨j,k,ij,ik,yj,yk,jk⟩ := arms g s.edge
  exact (amount_at g s.edge ij ik yj yk jk).trans (s.sum x y j k s.edge ij ik yj yk jk)

/-- A unique choice at the deleted edge, with the original field on every arm. -/
theorem Opened.fill (o : Opened G x y f) (g : Geometry G) (z : amount G f x ≠ 0) :
    Boundary G (f + pulse x y (amount G f x)) 0 ∧
    (∀ i j, G.Adj i j → (f + pulse x y (amount G f x)) s(i,j) ≠ 0) ∧
    (∀ e, e ≠ s(x,y) → (f + pulse x y (amount G f x)) e = f e) := by
  have b := (o.conserved g).add (pulse_boundary g o.edge (amount G f x))
  rw [show ∀ t : V → Ink, t + t = 0 from fun t => funext fun _ => ink_twice _] at b
  refine ⟨b,?_,fun e ne => by simp [pulse,ne]⟩
  intro i j e
  by_cases h : s(i,j) = s(x,y)
  · simp [pulse,h,(o.zero _ _ o.edge).mpr rfl,z]
  simpa [pulse,h] using mt (o.zero i j e).mp h

theorem Opened.colour (o : Opened G x y f) (g : Geometry G) (z : amount G f x ≠ 0) :
    TaitColorable G := by
  obtain ⟨b,n,_⟩ := o.fill g z
  apply (exists_taitEdgeColoring_iff_exists_nowhereZeroFlow_of_degree_eq_three
    (fun i => (degree_instance_independent i _ _).trans (g.cubic i))).mpr
  exact ⟨_,graph_boundary g b, by rintro ⟨⟨i,j⟩,e⟩; exact n i j e⟩

theorem gain {p : V → F2} {D : Finset V} (g : Geometry G) (n : Narrow G p D)
    (s : Single G x y f) (w : Walk G x y f h) (z : amount G h x ≠ 0) :
    ∃ q, Better G p q := gain_of_tait g n ((preserved (entry s) w).colour g z)

end
end FourColor.Augment.Local.Port
