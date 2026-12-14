import MettapediaFourColor.WheelNeighborhood
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# When an embedded patch exhausts the ambient map

Mark a spoke when it comes from the patch. Two distinct triangles of
the patch at a marked spoke occupy both neighbouring slots in the ambient
rotation, provided ambient triangles are facial. The mark therefore
propagates around the vertex, then along every walk. No search for a
colouring or enumeration of ambient attachments is involved.
-/
namespace FourColor.FaceSaturation

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap

variable {V : Type*} {G : SimpleGraph V} (rotation : Data G)

/-- Two distinct witnesses, both attached to the very same edge. -/
def Wings (G : SimpleGraph V) : Prop := ∀ ⦃x y⦄, G.Adj x y →
  ∃ a b, a ≠ b ∧ G.Adj x a ∧ G.Adj y a ∧ G.Adj x b ∧ G.Adj y b

theorem wings [Finite V] [G.LocallyFinite] (cyclic : rotation.IsVertexwiseCyclic)
    (tri : Triangular rotation) (low : ∀ v, 3 ≤ G.degree v) : Wings G := by
  intro x y edge
  let d : G.Dart := ⟨(x,y),edge⟩
  have bound : 3 ≤ G.degree d.fst := low x
  let a := rotation.vertexRotation d
  let b := rotation.vertexRotation.symm d
  have ea : G.Adj x a.snd := by
    have e := a.adj
    rwa [show a.fst = x from rotation.vertexRotation_fst d] at e
  have eb : G.Adj y b.snd := by
    rw [show b.snd = _ from FacialStarCompletion.across_edge rotation tri d]
    have e := (rotation.vertexRotation d.symm).adj
    rwa [rotation.vertexRotation_fst] at e
  have xb : G.Adj x b.snd := by
    have e := rotation.vertexRotation_fst b
    rw [show rotation.vertexRotation b = d from rotation.vertexRotation.apply_symm_apply d] at e
    have hit := b.adj
    rw [← e] at hit
    exact hit
  refine ⟨a.snd,b.snd,?_,ea,consecutive_adjacent rotation tri d,xb,eb⟩
  intro same
  have eq : WheelNeighborhood.neighbor rotation d (⟨1,by omega⟩ : Fin (G.degree d.fst)) =
      WheelNeighborhood.neighbor rotation d
        (⟨G.degree d.fst - 1,by omega⟩ : Fin (G.degree d.fst)) := by
    simpa only [WheelNeighborhood.neighbor,WheelNeighborhood.around,pow_one,
      FacialStarCompletion.pow_pred rotation cyclic] using same
  have indices := congrArg Fin.val
    (WheelNeighborhood.neighbor_injective rotation d cyclic rfl (by omega) eq)
  simp only at indices
  omega

def Facial (rotation : Data G) : Prop := ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
  Corner rotation a b c ∨ Corner rotation a c b

private theorem next_of_pair (facial : Facial rotation) {x y a b : V}
    (xy : G.Adj x y) (ne : a ≠ b) (xa : G.Adj x a) (ya : G.Adj y a)
    (xb : G.Adj x b) (yb : G.Adj y b) :
    (rotation.vertexRotation ⟨(x,y),xy⟩).snd = a ∨
    (rotation.vertexRotation ⟨(x,y),xy⟩).snd = b := by
  rcases facial x y a xy ya xa.symm with ⟨_,_,f⟩ | ⟨_,_,r⟩
  · exact Or.inl (congrArg (fun d : G.Dart => d.snd) f)
  rcases facial x y b xy yb xb.symm with ⟨_,_,f⟩ | ⟨_,_,s⟩
  · exact Or.inr (congrArg (fun d : G.Dart => d.snd) f)
  exact (ne (congrArg (fun d : G.Dart => d.snd)
    (rotation.vertexRotation.injective (r.trans s.symm)))).elim

variable [G.LocallyFinite] {W : Type*} {H : SimpleGraph W} (f : H →g G)

include rotation in
theorem lift_edge [Finite V] (cyclic : rotation.IsVertexwiseCyclic)
    (facial : Facial rotation) (wing : Wings H) (inj : Function.Injective f)
    (live : ∀ x, ∃ y, H.Adj x y) (x : W) {v : V} (e : G.Adj (f x) v) :
    ∃ y, H.Adj x y ∧ f y = v := by
  obtain ⟨y,xy⟩ := live x
  let d : G.Dart := ⟨(f x,f y),f.map_adj xy⟩
  have all (n : ℕ) : ∃ z, H.Adj x z ∧ f z = ((rotation.vertexRotation ^ n) d).snd := by
    induction n with
    | zero => exact ⟨y,xy,rfl⟩
    | succ k ih =>
      obtain ⟨z,xz,eq⟩ := ih
      have actual : (rotation.vertexRotation ^ k) d =
          (⟨(f x,f z), f.map_adj xz⟩ : G.Dart) :=
        by
          apply Dart.ext
          apply Prod.ext
          · exact FacialStarCompletion.pow_fst rotation d k
          · exact eq.symm
      rw [pow_succ',Equiv.Perm.mul_apply,actual]
      obtain ⟨a,b,diff,xa,za,xb,zb⟩ := wing xz
      rcases next_of_pair rotation facial (f.map_adj xz) (inj.ne diff)
          (f.map_adj xa) (f.map_adj za) (f.map_adj xb) (f.map_adj zb) with h | h
      · exact ⟨a,xa,h.symm⟩
      · exact ⟨b,xb,h.symm⟩
  obtain ⟨n,_,eq⟩ := FacialStarCompletion.covers rotation cyclic d
    (⟨(f x,v),e⟩ : G.Dart) rfl
  simpa only [eq] using all n

theorem onto [Finite V] [Nonempty W] (connected : G.Connected)
    (cyclic : rotation.IsVertexwiseCyclic) (facial : Facial rotation)
    (wing : Wings H) (inj : Function.Injective f)
    (live : ∀ x, ∃ y, H.Adj x y) : Function.Surjective f := by
  have along {u v : V} (walk : G.Walk u v) (start : ∃ x, f x = u) : ∃ y, f y = v := by
    induction walk with
    | nil => exact start
    | cons e _ ih =>
      obtain ⟨x,eq⟩ := start
      rw [← eq] at e
      obtain ⟨y,_,hit⟩ := lift_edge rotation f cyclic facial wing inj live x e
      exact ih ⟨y,hit⟩
  obtain ⟨x⟩ := ‹Nonempty W›
  intro v
  obtain ⟨path⟩ := connected (f x) v
  exact along path ⟨x,rfl⟩

end FourColor.FaceSaturation
