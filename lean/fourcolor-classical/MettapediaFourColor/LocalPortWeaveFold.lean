import MettapediaFourColor.LocalPortWeaveTree
import MettapediaFourColor.LocalPortCubePhase

/-!
# Transporting component exchanges and exceptional sites along a graph fold
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Weave
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor Push
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {H : SimpleGraph W} {p q r : W → Ink} {A : W → Ink → Prop}
  {i j k : W} {S T : Finset W} {n : ℕ}

variable {U : Type} {G : SimpleGraph U} {f : U → W} {a : Ink}

/-- A fold may identify many sites, but it cannot collapse an edge. -/
def Fold (G : SimpleGraph U) (H : SimpleGraph W) (f : U → W) :=
  ∀ ⦃x y⦄, G.Adj x y → H.Adj (f x) (f y)

theorem Fold.proper (h : Fold G H f) (ok : Vertex.Proper H p) :
    Vertex.Proper G (p ∘ f) :=
  fun _ _ e => ok (h e)

theorem Fold.phase (h : Fold G H f) (w : Vertex.Cube.Phase H p q a) :
    Vertex.Cube.Phase G (p ∘ f) (q ∘ f) a :=
  ⟨w.1,h.proper w.2.1,fun x => w.2.2 (f x)⟩

/-- A component can split in the larger graph. Switch all its lifts
in one phase. No assumption about the number of copies is needed. -/
theorem Fold.route [Finite U] (h : Fold G H f) (ok : Vertex.Proper H p)
    (w : Vertex.Route H p q) : Vertex.Route G (p ∘ f) (q ∘ f) := by
  induction w with
  | refl => exact ReflTransGen.refl
  | @tail u v path step ih =>
    obtain ⟨a,nz,i,rfl⟩ := step
    have d := Vertex.route_proper ok path
    have c : Vertex.Cube.Phase H u (Vertex.flip H u a i) a := by
      refine ⟨nz,Vertex.flip_proper d,fun j => ?_⟩
      simp only [Vertex.flip]
      split <;> simp
    exact ih.trans ((h.phase c).route (h.proper d))

theorem Fold.chain (h : Fold G H f) {x y : U}
    (w : (Vertex.chains G (p ∘ f) a).Reachable x y) :
    (Vertex.chains H p a).Reachable (f x) (f y) := by
  rw [reachable_iff_reflTransGen] at *
  induction w with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ⟨h e.1,e.2⟩

/-- A single flip lifts to one flip when every selected copy
is connected to a chosen lift of the starting site. -/
theorem Fold.flip (h : Fold G H f) {o : U}
    (lift : ∀ x, (Vertex.chains H p a).Reachable (f o) (f x) →
      (Vertex.chains G (p ∘ f) a).Reachable o x) :
    Vertex.flip H p a (f o) ∘ f = Vertex.flip G (p ∘ f) a o := by
  funext x
  have eq : (Vertex.chains H p a).Reachable (f o) (f x) ↔
      (Vertex.chains G (p ∘ f) a).Reachable o x := ⟨lift x,h.chain⟩
  simp only [Vertex.flip,Function.comp_apply,eq]

/-- Every edge has a lift. Over the selected component different
copies of a site can reach each other. These are local tests on
neighbouring layers even if the whole strip is long. -/
theorem Fold.single (h : Fold G H f) {o : U}
    (edges : ∀ ⦃i j⦄, H.Adj i j → ∃ x y, G.Adj x y ∧ f x = i ∧ f y = j)
    (copies : ∀ x y, f x = f y → (Vertex.chains H p a).Reachable (f o) (f x) →
      (Vertex.chains G (p ∘ f) a).Reachable x y) :
    Vertex.flip H p a (f o) ∘ f = Vertex.flip G (p ∘ f) a o := by
  refine h.flip fun x w => ?_
  have claim : ∀ j, (Vertex.chains H p a).Reachable (f o) j →
      ∀ y, f y = j → (Vertex.chains G (p ∘ f) a).Reachable o y := by
    intro j path
    rw [reachable_iff_reflTransGen] at path
    induction path with
    | refl => exact fun y e => copies o y e.symm .rfl
    | @tail i j prev e ih =>
      obtain ⟨v,u,d,vi,uj⟩ := edges e.1
      have z : (Vertex.chains G (p ∘ f) a).Adj v u := by
        refine ⟨d,?_⟩
        change p (f v) + p (f u) = a
        rw [vi,uj]
        exact e.2
      have b := (ih v vi).trans z.reachable
      exact fun y fy => b.trans (copies u y (uj.trans fy.symm) (h.chain b))
  exact claim _ w x rfl

/-- Only sites actually exceptional in the chosen solution need
single fibres. Other sites and edges can be repeated freely. -/
theorem Fold.cost (h : Fold G H f) [Finite U] {B : U → Ink → Prop}
    (ok : Vertex.Proper H r) (allow : ∀ i, A i (r i))
    (list : ∀ x c, A (f x) c → B x c)
    (pay : ∀ j, Outside p q j (r j) → j ∈ S)
    (once : ∀ x y, f x = f y → Outside p q (f x) (r (f x)) → x = y) :
    Within G (p ∘ f) (q ∘ f) B S.card := by
  let _ := Fintype.ofFinite U
  let R := Finset.univ.filter (fun x => Outside p q (f x) (r (f x)))
  refine ⟨r ∘ f,h.proper ok,fun i => list i _ (allow _),R,?_,
    fun i m => Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩⟩
  exact Finset.card_le_card_of_injOn f
    (fun x hx => pay _ (Finset.mem_filter.mp hx).2)
    fun x hx y _ e => once x y e (Finset.mem_filter.mp hx).2

end
end FourColor.Augment.Local.Port.Dual.Moment.Weave
