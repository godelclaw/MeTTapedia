import MettapediaFourColor.IntrinsicSphericalAssembly
import MettapediaFourColor.IntrinsicPieceEmbeddings

/-!
# Removing simplicial vertices from a spherical triangulation

A vertex whose neighbours form a clique of size at most three supplies
an actual triangle cut. Deleting any collection of such vertices while
retaining at least four vertices leaves a spherical triangulation, with
the rotation obtained from actual induced darts.
-/

namespace FourColor.SimplicialSphericalPruning

open Mettapedia.GraphTheory.FourColor
open CliqueSeparatorColouring IntrinsicSphericalAssembly

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def Simplicial (v : V) : Prop := ∃ neighbours : Finset V,
  G.IsClique (neighbours : Set V) ∧ neighbours.card ≤ 3 ∧
    ∀ w, G.Adj v w → w ∈ neighbours

theorem split_vertex (v : V) (large : 4 < Fintype.card V)
    (simplicial : Simplicial G v) :
    ∃ right, Split G Finset.univ (Finset.univ.erase v) right := by
  obtain ⟨n,clique,small,covers⟩ := simplicial
  refine ⟨insert v n,?_⟩
  have intersection : Finset.univ.erase v ∩ insert v n ⊆ n := by
    intro w member
    exact (Finset.mem_insert.mp (Finset.mem_inter.mp member).2).resolve_left
      (Finset.mem_erase.mp (Finset.mem_inter.mp member).1).1
  refine ⟨Finset.subset_univ _,Finset.subset_univ _,?_,?_,?_,?_,?_,?_⟩
  · ext w
    simp only [Finset.mem_union,Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_insert]
    tauto
  · exact Finset.card_erase_lt_of_mem (Finset.mem_univ v)
  · have count := Finset.card_insert_le v n
    simp only [Finset.card_univ]
    omega
  · intro a ha b hb different
    exact clique (intersection ha) (intersection hb) different
  · exact (Finset.card_le_card intersection).trans small
  · intro a b al ar br bl adjacent
    have same : b = v := by simpa using bl
    subst b
    exact ar (Finset.mem_insert_of_mem (covers a adjacent.symm))

theorem one (rotation : SimpleGraphDartRotation.Data G)
    (sphere : SphericalSixStarSupply.Sphere G rotation) (v : V)
    (large : 4 < Fintype.card V) (simplicial : Simplicial G v) :
    ∃ reduced : SimpleGraphDartRotation.Data (G.induce (↑(Finset.univ.erase v) : Set V)),
      SphericalSixStarSupply.Sphere _ reduced := by
  obtain ⟨right,split⟩ := split_vertex G v large simplicial
  let cut := cut_of_split G rotation sphere split
  exact ⟨_,cut.sphereLeft⟩

def inclusion (s : Finset V) : G.induce (s : Set V) ↪g G where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := Iff.rfl

def restrictSet (ambient target : Finset V) : Finset ↥(ambient : Set V) :=
  Finset.univ.filter (fun v => v.val ∈ target)

theorem restrict_image {ambient target : Finset V} (inside : target ⊆ ambient) :
    (restrictSet ambient target).map (inclusion G ambient).toEmbedding = target := by
  ext v
  constructor
  · rintro member
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp member
    exact (Finset.mem_filter.mp hw).2
  · intro member
    exact Finset.mem_map.mpr ⟨⟨v,inside member⟩,by simp [restrictSet,member],rfl⟩

theorem simplicial_induced {s : Finset V} {v : ↥(s : Set V)}
    (simplicial : Simplicial G v.val) : Simplicial (G.induce (s : Set V)) v := by
  obtain ⟨n,clique,small,covers⟩ := simplicial
  refine ⟨restrictSet s n,?_,?_,?_⟩
  · intro a ha b hb different
    change G.Adj a.val b.val
    exact clique ((Finset.mem_filter.mp ha).2) ((Finset.mem_filter.mp hb).2)
      (fun eq => different (Subtype.ext eq))
  · have image : (restrictSet s n).map (inclusion G s).toEmbedding ⊆ n := by
      intro w hw
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hw
      exact (Finset.mem_filter.mp hx).2
    have count := Finset.card_le_card image
    rw [Finset.card_map] at count
    exact count.trans small
  · intro w edge
    simpa [restrictSet] using covers w.val edge

/-- The vertices to be removed may be specified simultaneously. Intrinsic
simpliciality supplies each native deletion; no removal history is input. -/
theorem retained {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (rotation : SimpleGraphDartRotation.Data G)
    (sphere : SphericalSixStarSupply.Sphere G rotation) (core : Finset V)
    (size : 4 ≤ core.card) (outside : ∀ v, v ∉ core → Simplicial G v) :
    ∃ reduced : SimpleGraphDartRotation.Data (G.induce (core : Set V)),
      SphericalSixStarSupply.Sphere _ reduced := by
  by_cases full : core = Finset.univ
  · subst core
    exact ⟨_,SphericalGraphIsomorphism.sphere (SphericalGraphIsomorphism.toUniv (G := G))
      rotation sphere⟩
  · have missing : ¬ ∀ v, v ∈ core := by
      intro all
      exact full (Finset.eq_univ_of_forall all)
    obtain ⟨v,fresh⟩ := not_forall.mp missing
    let left := Finset.univ.erase v
    have inside : core ⊆ left := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨fun same => fresh (same ▸ hw),Finset.mem_univ w⟩
    have smaller : left.card < Fintype.card V := by
      simpa only [left,Finset.card_univ] using
        Finset.card_erase_lt_of_mem (Finset.mem_univ v)
    have count := Finset.card_le_card inside
    have large : 4 < Fintype.card V := by omega
    obtain ⟨next,nextSphere⟩ := one G rotation sphere v large (outside v fresh)
    let H := G.induce (left : Set V)
    let target := restrictSet left core
    have image : target.map (inclusion G left).toEmbedding = core := restrict_image G inside
    have targetSize : 4 ≤ target.card := by
      have eq := congrArg Finset.card image
      rw [Finset.card_map] at eq
      omega
    have remaining : ∀ w, w ∉ target → Simplicial H w := by
      intro w freshW
      apply simplicial_induced G
      apply outside w.val
      simpa only [target,restrictSet,Finset.mem_filter,Finset.mem_univ,true_and] using freshW
    obtain ⟨final,finalSphere⟩ := retained H next nextSphere target targetSize remaining
    let copy : H.induce (target : Set _) ≃g G.induce (core : Set V) :=
      image ▸ IntrinsicPieceEmbeddings.inducedIso (inclusion G left) target
    exact ⟨_,SphericalGraphIsomorphism.sphere copy final finalSphere⟩
termination_by Fintype.card V
decreasing_by
  have cardinal : Fintype.card ↥(left : Set V) = left.card := by
    calc
      _ = Fintype.card ↥left := Fintype.card_congr (Equiv.refl _)
      _ = _ := Fintype.card_coe _
  change Fintype.card ↥(left : Set V) < Fintype.card V
  rw [cardinal]
  exact smaller

end
end FourColor.SimplicialSphericalPruning
