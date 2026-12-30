import MettapediaFourColor.HexTurnIncidence
import MettapediaFourColor.HexTurnAssemble

/-!
# The opposite comparison identity across an ordinary exterior
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Finset
variable {V A I J : Type} {G : SimpleGraph V} {D : V → Prop}
  {l t : V → F2} {c : V → A} {a b : I → Fin 3 → V} {s : J → Fin 3 → V}

/-- On each fixed palette the ordinary edges are bipartite, with
colouring t. The label c is constant along these edges. It need
not distinguish all different connected components. -/
def Exterior (G : SimpleGraph V) (D : V → Prop) (l t : V → F2) (c : V → A) :=
  ∀ ⦃x y⦄, ¬ D x → ¬ D y → G.Adj x y → l x = l y → c x = c y ∧ t x ≠ t y

def Alternates (D : V → Prop) (l : V → F2) (a b : I → Fin 3 → V) :=
  ∀ i j, ¬ D (a i j) ∧ ¬ D (b i j) ∧ l (a i j) = 0 ∧ l (b i j) = 1

/-- All edge occurrences, ordinary and on the rims of holes. -/
abbrev Faces (I J : Type) := Side I ⊕ J × Fin 3

def ends (a b : I → Fin 3 → V) (s : J → Fin 3 → V) : Faces I J → V × V
  | .inl e => edge a b e
  | .inr (j,d) => (s j d, s j (step d))

/-- Triangles and open hexagons cover each unoriented edge in pairs.
We allow different holes to share boundary edges. -/
structure Tiling (G : SimpleGraph V) (D : V → Prop)
    (a b : I → Fin 3 → V) (s : J → Fin 3 → V) : Prop where
  ordinary : ∀ j d, ¬ D (s j d) ∧ G.Adj (s j d) (s j (step d))
  paired : ∃ f : Faces I J → Faces I J, ∀ e, f (f e) = e ∧ f e ≠ e ∧
    (ends a b s (f e) = ends a b s e ∨ ends a b s (f e) = (ends a b s e).swap)

private def flux (l : V → F2) (c : V → A) (f : A → A → F2) (x y : V) :=
  if l x = l y then 0 else if l x = 0 then f (c x) (c y) else f (c y) (c x)

private theorem flux_symm (f : A → A → F2) (x y : V) :
    flux l c f x y = flux l c f y x := by
  unfold flux
  generalize l x = u
  generalize l y = v
  fin_cases u <;> fin_cases v <;> simp

private theorem flux_zero (f : A → A → F2) (x y z : V)
    (h : l x = l y → c x = c y) (g : l y = l z → c y = c z)
    (e : l z = l x → c z = c x) :
    flux l c f x y + flux l c f y z + flux l c f z x = 0 := by
  have two : l x = l y ∨ l y = l z ∨ l z = l x := by
    exact (by decide : ∀ u v w : F2, u = v ∨ v = w ∨ w = u) _ _ _
  rcases two with d|d|d
  · rw [flux_symm f z x]
    simp [flux,d,h d]
  · rw [flux_symm f z x]
    simp [flux,d,g d,add_zero]
  rw [flux_symm f y z]
  simp [flux,d,e d]

def labels (c : V → A) (a : I → Fin 3 → V) (i : I) := c ∘ a i

theorem Tiling.closed [Fintype I] [Finite J] (h : Tiling G D a b s)
    (e : Exterior G D l t c) (alt : Alternates D l a b) :
    Closed (labels c a) (labels c b) := by
  intro f
  let _ := Fintype.ofFinite J
  let value := fun p : V × V => flux l c f p.1 p.2
  let r (u : Faces I J) := value (ends a b s u)
  have symm (p : V × V) : value p.swap = value p := flux_symm f _ _
  have all : ∑ u, r u = 0 := by
    obtain ⟨m,hm⟩ := h.paired
    apply sum_involution (fun u _ => m u)
    · intro u _
      unfold r
      rcases (hm u).2.2 with d|d
      · rw [d,zmod2_add_self]
      rw [d,symm,zmod2_add_self]
    · exact fun u _ _ => (hm u).2.1
    · exact fun _ _ => mem_univ _
    exact fun u _ => (hm u).1
  have out (j : J) : ∑ d, r (.inr (j,d)) = 0 := by
    have link (d : Fin 3) (eq : l (s j d) = l (s j (step d))) :
        c (s j d) = c (s j (step d)) :=
      (e (h.ordinary _ _).1 (h.ordinary _ _).1 (h.ordinary _ _).2 eq).1
    rw [Fin.sum_univ_three]
    exact flux_zero f (s j 0) (s j 1) (s j 2) (link 0) (link 1) (link 2)
  have hole (i : I) : ∑ d, r (.inl (i,d)) = rimSum f (labels c a i) (labels c b i) := by
    have cross (u v) : flux l c f (a i u) (b i v) = f (c (a i u)) (c (b i v)) := by
      simp [flux,(alt i u).2.2.1,(alt i v).2.2.2]
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fintype.sum_bool,r,ends,edge,value, Bool.false_eq_true,ite_true,ite_false,cross]
    change f (c (a i 0)) (c (b i 2)) + f (c (a i 0)) (c (b i 1)) +
      (f (c (a i 1)) (c (b i 0)) + f (c (a i 1)) (c (b i 2))) +
      (f (c (a i 2)) (c (b i 1)) + f (c (a i 2)) (c (b i 0))) = _
    simp only [rimSum,labels,Function.comp_apply]
    abel
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type
    (fun p : J × Fin 3 => r (.inr p))] at all
  simpa only [hole,out,sum_const_zero,add_zero] using all

end
end FourColor.HexTurn
