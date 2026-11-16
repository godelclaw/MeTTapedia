import MettapediaFourColor.CyclicBandQuotient
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Every fibre of the band collapse is connected

The initial segment in each column is the image of one actual path graph.
Every positive target level has a singleton fibre. Thus the exact quotient
proved earlier has connected branch sets, independently of any colouring.
-/
namespace FourColor.CyclicBandQuotient
open SimpleGraph
variable {I : Type*} (c : Equiv.Perm I) (k p : ℕ)

abbrev fibre (v : CyclicBandFold.Vertex k I) :=
  (CyclicBandFold.graph c (k+2*p)).induce {w | map k p w = v}

def initial (i : I) (r : Fin (2*p+1)) :
    {w : CyclicBandFold.Vertex (k+2*p) I // map k p w = (0,i)} :=
  ⟨(⟨r.val,by have bound := r.isLt; omega⟩,i),by
    apply Prod.ext
    · apply Fin.ext
      change r.val-2*p = 0
      have bound := r.isLt
      omega
    · rfl⟩

def initialHom (i : I) : pathGraph (2*p+1) →g fibre c k p (0,i) where
  toFun := initial k p i
  map_rel' := by
    intro r s edge
    rcases pathGraph_adj.mp edge with forward | backward
    · refine ⟨?_,Or.inl (Or.inr ⟨forward,Or.inl rfl⟩)⟩
      intro same
      have equal := congrArg (fun w : CyclicBandFold.Vertex (k+2*p) I => w.1.val) same
      change r.val = s.val at equal
      omega
    · refine ⟨?_,Or.inr (Or.inr ⟨backward,Or.inl rfl⟩)⟩
      intro same
      have equal := congrArg (fun w : CyclicBandFold.Vertex (k+2*p) I => w.1.val) same
      change r.val = s.val at equal
      omega

theorem initial_surjective (i : I) : Function.Surjective (initial k p i) := by
  rintro ⟨⟨r,j⟩,same⟩
  have levels := congrArg (fun w : CyclicBandFold.Vertex k I => w.1.val) same
  have columns := congrArg Prod.snd same
  change r.val-2*p = 0 at levels
  change j = i at columns
  subst j
  refine ⟨⟨r.val,by omega⟩,?_⟩
  apply Subtype.ext
  exact Prod.ext (Fin.ext rfl) rfl

theorem initial_connected (i : I) : (fibre c k p (0,i)).Connected :=
  (pathGraph_connected (2*p)).map (initialHom c k p i) (initial_surjective k p i)

theorem positive_fibre_unique (r : Fin (k+2)) (i : I) (positive : 0 < r.val)
    (v : CyclicBandFold.Vertex (k+2*p) I) (same : map k p v = (r,i)) :
    v = lift k p (r,i) := by
  rcases v with ⟨s,j⟩
  have levels := congrArg (fun w : CyclicBandFold.Vertex k I => w.1.val) same
  have columns := congrArg Prod.snd same
  change s.val-2*p = r.val at levels
  change j = i at columns
  apply Prod.ext
  · apply Fin.ext
    change s.val = r.val+2*p
    omega
  · exact columns

theorem fibre_connected (v : CyclicBandFold.Vertex k I) : (fibre c k p v).Connected := by
  rcases v with ⟨r,i⟩
  by_cases zero : r.val = 0
  · have same : r = 0 := Fin.ext zero
    subst r
    exact initial_connected c k p i
  · let root : {w : CyclicBandFold.Vertex (k+2*p) I // map k p w = (r,i)} :=
      ⟨lift k p (r,i),map_lift k p (r,i)⟩
    have unique : ∀ w : {w : CyclicBandFold.Vertex (k+2*p) I // map k p w = (r,i)},
        w = root := fun w => Subtype.ext
      (positive_fibre_unique k p r i (by omega) w.val w.property)
    exact { nonempty := ⟨root⟩
            preconnected := fun u v => by rw [unique u,unique v] }

end FourColor.CyclicBandQuotient
