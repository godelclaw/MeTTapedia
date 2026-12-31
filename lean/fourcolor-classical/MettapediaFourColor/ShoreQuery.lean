import MettapediaFourColor.ShoreRead

/-!
# Reusing one minor model for a family of boundary requests
-/
namespace FourColor.Augment.Local.Port.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open PhysicalKempeBoundary QuotientDartGeometry SingleClusterQuotient
variable {V U : Type} {G : SimpleGraph V} {q : V → U} {S T : Set V} {x y : V}

open Dual.Moment (erase)

variable {B : U → Set V} {T' : Type} {K : SimpleGraph U} {f : U → T'}

/-- The requested edges need only occur as contacts of the branch sets.
Extra contacts between different final blocks remain enforced. -/
structure Model (G : SimpleGraph V) (S : Set V) (B : U → Set V)
    (K : SimpleGraph U) : Prop where
  branches : Branches G B
  meets : ∀ ⦃i j⦄, K.Adj i j → Meets G (B i) (B j)
  strict : ∃ v, v ∉ S ∧ ∀ i, B i ≠ {v}
  visible : ∀ ⦃i j v w⦄, v ∈ S → w ∈ S → v ∈ B i → w ∈ B j → G.Adj v w → K.Adj i j

theorem Model.query [Finite V] (model : Model G S B K)
    (small : Supply G) (conn : G.Connected)
    (pc : Pieces K f)
    (safe : ∀ ⦃i j v w⦄, v ∈ S → w ∈ S → v ∈ B i → w ∈ B j → K.Adj i j → f i ≠ f j) :
    ∃ p u, Vertex.Proper (erase G (· ∉ S)) p ∧ (∀ ⦃i v⦄, v ∈ B i → p v = u i) ∧
      OnPieces K f u := by
  let r := Set.rangeFactorization f
  have pr : Pieces K r := by
    rintro ⟨_,i,rfl⟩
    have eq : RegionOf r (r i) = RegionOf f (f i) := by
      ext z
      exact Subtype.ext_iff
    change Solid K (RegionOf r (r i))
    rw [eq]
    exact pc _
  have onto : Function.Surjective r := by
    rintro ⟨_,i,rfl⟩
    exact ⟨i,rfl⟩
  have b := model.branches.bundle onto model.meets pr
  obtain ⟨v,out,hole⟩ := model.strict
  have strict (a) : bundle B r a ≠ {v} := by
    obtain ⟨i,rfl⟩ := onto a
    intro eq
    have sub : B i ⊆ ({v} : Set V) := by
      rw [← eq]
      exact fun _ h => ⟨i,rfl,h⟩
    obtain ⟨x,hx⟩ := model.branches.occupied i
    exact hole i (Set.Subset.antisymm sub
      (Set.singleton_subset_iff.mpr ((show x = v from sub hx) ▸ hx)))
  have legal : ∀ ⦃a v w⦄, v ∈ S → w ∈ S →
      v ∈ bundle B r a → w ∈ bundle B r a → ¬ G.Adj v w := by
    rintro _ _ _ l m ⟨i,rfl,h⟩ ⟨j,g,t⟩ e
    exact safe l m h t (model.visible l m h t e) (congrArg Subtype.val g.symm)
  obtain ⟨p,c,hp,read,distinct⟩ := small.read conn b out strict legal
  refine ⟨p,c ∘ r,hp,fun i _ h => read (i := r i) ⟨i,rfl,h⟩,?_⟩
  intro i j e
  constructor
  · intro eq
    by_contra bad
    obtain ⟨x,g,y,h,a⟩ := model.meets e
    have ne : r i ≠ r j := fun k => bad (congrArg Subtype.val k)
    exact distinct ne ⟨x,⟨i,rfl,g⟩,y,⟨j,rfl,h⟩,a⟩ eq
  · intro eq
    exact congrArg c (show r i = r j from Subtype.ext eq)

end
end FourColor.Augment.Local.Port.Region
