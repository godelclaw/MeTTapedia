import Mettapedia.GraphTheory.FourColor.TriangularCellSubdivision
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationSpliceConstructor
import Mettapedia.GraphTheory.FourColor.PhysicalForkCodeFaces

/-!
# Literal uniform refinement of a triangular cell decomposition

An interior fine edge crosses its adjacent elementary triangle. A coarse
edge pairs the two displayed boundary sides in opposite segment order.
The complete fine edge involution and vertex rotation are constructed from
these rules. In particular, no fine adjacency or row occurrence is supplied
as a hypothesis.
-/

namespace Mettapedia.GraphTheory.FourColor.TriangularRefinement

open GoertzelV24RotationSpliceConstructor
namespace Cell
export TriangularCellSubdivision (Triangle Dart Boundary up down boundaryDart segment reverse)
end Cell

/-- The original coarse triangles, their sides, and their edge partners. -/
structure Coarse (C : Type) where
  mate : Equiv.Perm (C × Fin 3)
  involutive : ∀ d, mate (mate d) = d
  separate : ∀ d, (mate d).1 ≠ d.1
  outer : C

variable {C : Type} (A : Coarse C) {k : ℕ}

abbrev Vertex (C : Type) (k : ℕ) := C × Cell.Triangle k
abbrev Dart (C : Type) (k : ℕ) := C × Cell.Dart k

/-- The actual edge mate of a fine triangle side. -/
def flip (d : Dart C k) : Dart C k :=
  if Cell.Boundary d.2 then
    let p := A.mate (d.1,d.2.2)
    (p.1,Cell.boundaryDart p.2 (Cell.reverse (Cell.segment d.2)))
  else (d.1,TriangularCellSubdivision.flip d.2)

theorem flip_interior (c : C) (d : Cell.Dart k) (h : ¬ Cell.Boundary d) :
    flip A (c,d) = (c,TriangularCellSubdivision.flip d) := by
  simp [flip,h]

@[simp] theorem flip_boundary (c : C) (s : Fin 3) (t : Fin k) :
    flip A (c,Cell.boundaryDart s t) =
      ((A.mate (c,s)).1,Cell.boundaryDart (A.mate (c,s)).2 (Cell.reverse t)) := by
  simp [flip,TriangularCellSubdivision.boundaryDart_boundary]

theorem flip_involutive (d : Dart C k) : flip A (flip A d) = d := by
  rcases d with ⟨c,d⟩
  by_cases h : Cell.Boundary d
  · rw [← TriangularCellSubdivision.boundaryDart_segment d h]
    simp only [flip_boundary,
      TriangularCellSubdivision.reverse_reverse]
    have back := A.involutive (c,d.2)
    simpa only [Prod.eta] using congrArg
      (fun p : C × Fin 3 => (p.1,Cell.boundaryDart p.2 (Cell.segment d))) back
  · rw [flip_interior A c d h,
      flip_interior A c _ (fun hb => h ((TriangularCellSubdivision.boundary_flip_iff d).mp hb)),
      TriangularCellSubdivision.flip_involutive]

theorem flip_vertex_ne (d : Dart C k) :
    ((flip A d).1,(flip A d).2.1) ≠ (d.1,d.2.1) := by
  rcases d with ⟨c,d⟩
  by_cases h : Cell.Boundary d
  · intro same
    have first := congrArg Prod.fst same
    simp only [flip, h, ite_true] at first
    exact A.separate (c,d.2) first
  · rw [flip_interior A c d h]
    intro same
    exact TriangularCellSubdivision.flip_vertex_ne d h (congrArg Prod.snd same)

def alpha : Equiv.Perm (Dart C k) where
  toFun := flip A
  invFun := flip A
  left_inv := flip_involutive A
  right_inv := flip_involutive A

def sideRotation : Equiv.Perm (Fin 3) where
  toFun s := s+1
  invFun s := s-1
  left_inv s := by simp
  right_inv s := by simp

def rho : Equiv.Perm (Dart C k) :=
  Equiv.prodCongr (Equiv.refl C)
    (Equiv.prodCongr (Equiv.refl (Cell.Triangle k)) sideRotation)

variable [Fintype C] [DecidableEq C] [NeZero k]

/-- Every old coarse edge and every interior fine edge is retained with
its explicit mate. Edge names are the computed two-dart orbits. -/
def rewired : RewiredDartSystem (Vertex C k) (Dart C k) where
  vertOf d := (d.1,d.2.1)
  alpha := alpha A
  rho := rho
  alpha_involutive := flip_involutive A
  alpha_fixfree := by
    intro d same
    exact flip_vertex_ne A d (congrArg (fun d : Dart C k => (d.1,d.2.1)) same)
  vert_rho _ := rfl
  outer := (A.outer,(Cell.up k 0 0 (by have := NeZero.pos k; omega),0))
  no_self_loops d same := flip_vertex_ne A d same.symm

noncomputable def map : RotationSystem (Vertex C k) (rewired (k := k) A).Edge :=
  (rewired (k := k) A).toRotationSystem

@[simp] theorem map_alpha (d : Dart C k) : (map A).alpha d = flip A d := rfl

@[simp] theorem map_rho (d : Dart C k) :
    (map A).rho d = (d.1,(d.2.1,d.2.2+1)) := rfl

@[simp] theorem map_vert (d : Dart C k) :
    (map A).vertOf d = (d.1,d.2.1) := rfl

/-- The three displayed sides are the entire cyclic star of each fine
vertex; this is derived from the constructor, not an ambient assumption. -/
theorem map_cubic3 : PhysicalForkCodeFaces.Cubic3 (map (k := k) A) := by
  constructor
  · rintro ⟨c,t,s⟩
    change (c,(t,s+1+1+1)) = (c,(t,s))
    fin_cases s <;> rfl
  · rintro ⟨c,t,s⟩ ⟨c',t',s'⟩ same
    change (c',t') = (c,t) at same
    rcases Prod.mk.inj same with ⟨rfl,rfl⟩
    have sides : ∀ a b : Fin 3, b = a ∨ b = a+1 ∨ b = a+1+1 := by decide +kernel
    change (c',t',s') = (c',t',s) ∨
      (c',t',s') = (c',t',s+1) ∨ (c',t',s') = (c',t',s+1+1)
    rcases sides s s' with h | h | h
    · exact Or.inl (congrArg (fun u => (c',t',u)) h)
    · exact Or.inr (Or.inl (congrArg (fun u => (c',t',u)) h))
    · exact Or.inr (Or.inr (congrArg (fun u => (c',t',u)) h))
  · rintro ⟨c,t,s⟩ same
    have hs := congrArg (fun d : Dart C k => d.2.2) same
    change s+1 = s at hs
    fin_cases s <;> norm_num at hs

end Mettapedia.GraphTheory.FourColor.TriangularRefinement
