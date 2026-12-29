import MettapediaFourColor.LocalPortPairedGraph

/-!
# Simultaneous reconstruction of a network of paths

Only the internal sites are disjoint. Test every end and every
guard on the same exterior colouring. The proof gives one function
on the entire graph and an equation for its values along each path.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Paired
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Packs (spare avoids)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {ι : Type*} {G : SimpleGraph W} {p q : W → Ink}
  {a b : ι → W} {s : ι → List (Tile W)}

def Inside (s : ι → List (Tile W)) (x : W) := ∃ i, x ∈ sites (s i)

structure Network (G : SimpleGraph W) (p : W → Ink) (a b : ι → W)
    (s : ι → List (Tile W)) : Prop where
  wire : ∀ i, Wiring G (Inside s) p (a i) (s i) (b i)
  left : ∀ i, ¬ Inside s (a i)
  right : ∀ i, ¬ Inside s (b i)
  once : ∀ i, (sites (s i)).Nodup
  unique : ∀ ⦃i j x⦄, x ∈ sites (s i) → x ∈ sites (s j) → i = j

def Test (p : W → Ink) (a b : ι → W) (s : ι → List (Tile W)) :=
  ∀ i, Pass (p (a i)) ((s i).map (guards p)) (p (b i))

def wanted (p : W → Ink) (a b : ι → W) (s : ι → List (Tile W)) (i : ι) :=
  paint (p (a i)) ((s i).map (guards p)) (p (b i))

theorem Network.restore (net : Network G p a b s)
    (ex : Vertex.Proper (erase G (Inside s)) p) (tests : Test p a b s) :
    ∃ q, Agrees (Inside s) p q ∧ Vertex.Proper G q ∧
      ∀ i, (s i).map (inks q) = wanted p a b s i := by
  have one (i) : ∃ q, (s i).map (inks q) = wanted p a b s i := by
    obtain ⟨q,_,r⟩ := write p (net.once i)
      ((show (s i).length = ((s i).map (guards p)).length by simp).trans
        (length (p (a i)) (p (b i)) _))
    exact ⟨q,r⟩
  choose z hz using one
  let q (x : W) := if m : Inside s x then z m.choose x else p x
  have agree : Agrees (Inside s) p q := fun i m => dite_eq_right m
  have read (i) : (s i).map (inks q) = wanted p a b s i := by
    have get (x) (m : x ∈ sites (s i)) : q x = z i x := by
      have h : Inside s x := ⟨i,m⟩
      simp only [q,dite_eq_left h,net.unique h.choose_spec m]
    rw [← hz i]
    apply List.map_congr_left
    intro t mt
    obtain ⟨u,v⟩ := member mt
    exact Prod.ext (get _ u) (get _ v)
  have atSite (x y) (m : Inside s x) (xy : G.Adj x y) : q x ≠ q y := by
    obtain ⟨i,k⟩ := m
    have col : Paint (q (a i)) ((s i).map (guards p)) (q (b i)) ((s i).map (inks q)) := by
      rw [agree _ (net.left i),agree _ (net.right i),read i]
      exact construct (tests i)
    exact ((net.wire i).check agree col).2 x k y xy
  refine ⟨q,agree,?_,read⟩
  intro x y xy
  by_cases u : Inside s x
  · exact atSite x y u xy
  by_cases v : Inside s y
  · exact (atSite y x v xy.symm).symm
  rw [agree _ u,agree _ v]
  exact ex ⟨u,v,xy⟩

theorem Network.observe (net : Network G p a b s) (agree : Agrees (Inside s) p q)
    (ok : Vertex.Proper G q) (apart : ∀ i, ∀ t ∈ s i, p t.h ≠ p t.x) :
    Test p a b s := by
  intro i
  have read := (net.wire i).read agree ok
  rw [agree _ (net.left i),agree _ (net.right i)] at read
  apply necessary read
  intro g h
  obtain ⟨t,m,rfl⟩ := List.mem_map.mp h
  exact apart i t m

theorem Network.exact (net : Network G p a b s)
    (ex : Vertex.Proper (erase G (Inside s)) p)
    (apart : ∀ i, ∀ t ∈ s i, p t.h ≠ p t.x) :
    (∃ q, Agrees (Inside s) p q ∧ Vertex.Proper G q) ↔ Test p a b s := by
  constructor
  · rintro ⟨q,h,j⟩
    exact net.observe h j apart
  intro h
  obtain ⟨q,m,w,_⟩ := net.restore ex h
  exact ⟨q,m,w⟩

/-- Selection may change the exterior, provided the same selected
colouring works for every path. -/
theorem Network.exchange (ex : Vertex.Proper (erase G (Inside s)) p)
    (net : Network G q a b s) (r : Vertex.Route (erase G (Inside s)) p q)
    (tests : Test q a b s) :
    ∃ z, Agrees (Inside s) q z ∧ Vertex.Proper G z ∧
      ∀ i, (s i).map (inks z) = wanted q a b s i :=
  net.restore (Vertex.route_proper ex r) tests


end
end FourColor.Augment.Local.Port.Dual.Moment.Paired
