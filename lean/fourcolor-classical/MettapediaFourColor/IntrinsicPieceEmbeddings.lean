import MettapediaFourColor.CliqueAtomEmbeddings
import MettapediaFourColor.SphericalGraphIsomorphism

/-!
# Transporting recognized pieces through induced embeddings

An induced graph embedding preserves every joint adjacency and separator.
The spherical base test is transported across the exact induced-copy
isomorphism, including the actual rotation and degree parity.
-/

namespace FourColor.IntrinsicPieceEmbeddings

open IntrinsicCliqueAtoms IntrinsicEulerianPieces

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)

def inducedIso (s : Finset V) :
    G.induce (s : Set V) ≃g H.induce (↑(s.map f.toEmbedding) : Set W) := by
  let forward (v : ↥(s : Set V)) : ↥(↑(s.map f.toEmbedding) : Set W) :=
    ⟨f v.val,Finset.mem_map.mpr ⟨v.val,v.2,rfl⟩⟩
  have bijective : Function.Bijective forward := by
    constructor
    · intro a b same
      exact Subtype.ext (f.injective (congrArg Subtype.val same))
    · intro w
      obtain ⟨v,hv,eq⟩ := Finset.mem_map.mp w.2
      exact ⟨⟨v,hv⟩,Subtype.ext eq⟩
  exact ⟨Equiv.ofBijective forward bijective,fun {_ _} => f.map_rel_iff⟩

theorem base_map [Fintype W] {s : Finset V} (base : Base G s) :
    Base H (s.map f.toEmbedding) := by
  rcases base with small | ⟨rotation,sphere,even⟩
  · exact Or.inl (by simpa only [Finset.card_map] using small)
  · exact SphericalGraphIsomorphism.induced_base rotation (inducedIso f s) sphere even

theorem recognized_map [Fintype W] {s : Finset V} (recognized : RecognizedPieces G s) :
    RecognizedPieces H (s.map f.toEmbedding) :=
  CliqueAtomEmbeddings.recognized_map f (Base G) (Base H)
    (fun _ good => base_map f good) recognized

theorem base_of_map {s : Finset V} (base : Base H (s.map f.toEmbedding)) : Base G s := by
  rcases base with small | ⟨rotation,sphere,even⟩
  · exact Or.inl (by simpa only [Finset.card_map] using small)
  · let copy := (inducedIso f s).symm
    exact Or.inr ⟨_,SphericalGraphIsomorphism.sphere copy rotation sphere,
      SphericalGraphIsomorphism.even copy even⟩

theorem recognized_of_map {s : Finset V}
    (recognized : RecognizedPieces H (s.map f.toEmbedding)) : RecognizedPieces G s := by
  intro t atom
  apply base_of_map f
  apply recognized
  refine ⟨Finset.map_subset_map.mpr atom.1,
    (CliqueAtomEmbeddings.atom_map_iff f).mpr atom.2.1,?_⟩
  intro u tu us atomic
  obtain ⟨u',inside,rfl⟩ := Finset.subset_map_iff.mp us
  have same := atom.2.2 u' (Finset.map_subset_map.mp tu) inside
    ((CliqueAtomEmbeddings.atom_map_iff f).mp atomic)
  exact congrArg (Finset.map f.toEmbedding) same

def inclusion (s : Finset V) : G.induce (s : Set V) ↪g G where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := Iff.rfl

theorem recognized_induced {s : Finset V} (recognized : RecognizedPieces G s) :
    RecognizedPieces (G.induce (s : Set V)) Finset.univ := by
  apply recognized_of_map (inclusion (G := G) s)
  have image : Finset.univ.map (inclusion (G := G) s).toEmbedding = s := by
    ext v
    simp [inclusion]
  rwa [image]

end
end FourColor.IntrinsicPieceEmbeddings
