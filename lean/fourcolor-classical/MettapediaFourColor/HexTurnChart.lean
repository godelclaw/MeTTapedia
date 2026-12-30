import MettapediaFourColor.HexTurnIncidence
import MettapediaFourColor.HexTurnCluster

/-!
# Filling an arbitrary arrangement of balanced hexagonal holes
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {I A B V : Type} {G : SimpleGraph V} {D : V → Prop}
  {x y z a b c i j k : V} {t : V → F2}

/-- Put the three opposite pairs in their slots. Either side can
be private in each face. -/
structure Chart (I A B V : Type) where
  left : A ↪ V
  right : B ↪ V
  apart : ∀ a b, left a ≠ right b
  first : I → Fin 3 → A
  second : I → Fin 3 → B
  primary : I → Bool

namespace Chart
variable (h : Chart I A B V)

def single (u : I) (d : Fin 3) : V :=
  if h.primary u then h.left (h.first u d) else h.right (h.second u d)

def double (u : I) (d : Fin 3) : V :=
  if h.primary u then h.right (h.second u d) else h.left (h.first u d)

def Includes (G : SimpleGraph V) (D : V → Prop) :=
  ∀ ⦃x y z a b c i j k⦄, Tile G D x y z a b c i j k → ∃ u, ∀ d,
    h.single u d = a ∧ h.double u d = i ∨ h.single u d = b ∧ h.double u d = j ∨
    h.single u d = c ∧ h.double u d = k

variable {h}

theorem Includes.matches (inc : h.Includes G D)
    (ok : ∀ u, ∃ d e, t (h.single u d) ≠ t (h.single u e) ∧
                           t (h.double u d) = t (h.double u e)) :
    Matches G D t := by
  intro x y z a b c i j k tile
  obtain ⟨u,s⟩ := inc tile
  obtain ⟨d,e,ne,eq⟩ := ok u
  have p := s d
  have q := s e
  unfold Turn
  grind

/-- All occurrences of a site use one assignment. -/
theorem merge (h : Chart I A B V) (f : A → F2) (g : B → F2) :
    ∃ t : V → F2, (∀ a, t (h.left a) = f a) ∧ ∀ b, t (h.right b) = g b := by
  classical
  let l (x : V) := ∃ a, h.left a = x
  let r (x : V) := ∃ b, h.right b = x
  refine ⟨fun x => if p : l x then f (Classical.choose p)
          else if q : r x then g (Classical.choose q) else 0,?_,?_⟩
  · intro a
    have p : l (h.left a) := ⟨_,rfl⟩
    dsimp only
    rw [dite_eq_left p]
    exact congrArg f (h.left.injective (Classical.choose_spec p))
  intro b
  have q : r (h.right b) := ⟨_,rfl⟩
  have p : ¬ l (h.right b) := fun ⟨a,e⟩ => h.apart _ _ e
  dsimp only
  rw [dite_eq_right p,dite_eq_left q]
  exact congrArg g (h.right.injective (Classical.choose_spec q))

theorem Includes.supply {d : I → Fin 3} [Fintype I] (inc : h.Includes G D)
    (fa : Free Finset.univ h.first d) (fb : Free Finset.univ h.second d) :
    ∃ t, Matches G D t := by
  obtain ⟨f,F⟩ := fa (fun i => if h.primary i then 1 else 0)
  obtain ⟨g,H⟩ := fb (fun i => if h.primary i then 0 else 1)
  obtain ⟨t,L,R⟩ := h.merge f g
  refine ⟨t,inc.matches ?_⟩
  intro u
  refine ⟨d u,step (d u),?_⟩
  have w := F u (Finset.mem_univ _)
  have v := H u (Finset.mem_univ _)
  have eq (a b : F2) (e : a + b = 0) : a = b :=
    add_right_cancel (e.trans (zmod2_add_self _).symm)
  cases e : h.primary u <;>
    simp only [single,double,e,Bool.false_eq_true,ite_true,ite_false,L,R] at *
  · exact ⟨(f2_add_eq_one_iff_ne _ _).mp v,eq _ _ w⟩
  exact ⟨(f2_add_eq_one_iff_ne _ _).mp w,eq _ _ v⟩

variable [Fintype I] [Fintype B] [DecidableEq A]

theorem Includes.balanced (inc : h.Includes G D)
    (closed : Closed h.first h.second)
    (room : Room Finset.univ (pool h.first)) (tie : Tied h.second)
    (card : Fintype.card B = Fintype.card I + 1) : ∃ t, Matches G D t := by
  obtain ⟨_,f⟩ := room.free
  exact inc.supply f (closed.dual f tie card)

theorem Includes.sparse [Fintype A] (inc : h.Includes G D)
    (pair : Paired h.first h.second) (dist : ∀ i, Function.Injective (h.first i))
    (lim : Sparse Finset.univ h.first) (ta : Tied h.first) (tb : Tied h.second)
    (ca : Fintype.card I < Fintype.card A) (cb : Fintype.card B = Fintype.card I + 1) :
    ∃ t, Matches G D t :=
  inc.balanced pair.closed (sparse_room dist lim ta ca) tb cb
end Chart

theorem balanced_colourable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (rotation : SimpleGraphDartRotation.Data G)
    (sphere : SphericalSixStarSupply.Sphere G rotation)
    (packed : Packed G D) (cov : Covered G D)
    [Fintype I] [Fintype B] [DecidableEq A] (h : Chart I A B V)
    (inc : h.Includes G D) (pair : Paired h.first h.second)
    (room : Room Finset.univ (pool h.first)) (tie : Tied h.second)
    (card : Fintype.card B = Fintype.card I + 1) : G.Colorable 4 := by
  obtain ⟨_,m⟩ := inc.balanced pair.closed room tie card
  obtain ⟨_,_,_,_,c⟩ := fill rotation sphere packed cov m
  exact c.four

end
end FourColor.HexTurn
