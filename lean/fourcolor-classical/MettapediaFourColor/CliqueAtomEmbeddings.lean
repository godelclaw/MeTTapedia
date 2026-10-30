import MettapediaFourColor.IntrinsicCliqueAtoms
import Mathlib.Data.Finset.Preimage

/-!
# Intrinsic pieces are preserved by induced graph embeddings

Mapping a separator preserves its clique, cross-edge exclusion and strict
cardinal descent. Conversely every separator of an embedded induced piece
pulls back. These exact laws transport recognition through constructors.
-/

namespace FourColor.CliqueAtomEmbeddings

open CliqueSeparatorColouring IntrinsicCliqueAtoms

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)

theorem split_map_iff {s left right : Finset V} :
    Split H (s.map f.toEmbedding) (left.map f.toEmbedding) (right.map f.toEmbedding) ↔
      Split G s left right := by
  have member (v : V) (t : Finset V) : f v ∈ t.map f.toEmbedding ↔ v ∈ t :=
    Finset.mem_map' f.toEmbedding
  constructor
  · intro split
    refine ⟨Finset.map_subset_map.mp split.left_subset,
      Finset.map_subset_map.mp split.right_subset,?_,?_,?_,?_,?_,?_⟩
    · apply Finset.map_injective f.toEmbedding
      simpa only [Finset.map_union] using split.cover
    · simpa only [Finset.card_map] using split.left_strict
    · simpa only [Finset.card_map] using split.right_strict
    · intro u hu v hv different
      apply f.map_rel_iff.mp
      apply split.clique
      · exact Finset.mem_inter.mpr ⟨(member u left).mpr (Finset.mem_inter.mp hu).1,
          (member u right).mpr (Finset.mem_inter.mp hu).2⟩
      · exact Finset.mem_inter.mpr ⟨(member v left).mpr (Finset.mem_inter.mp hv).1,
          (member v right).mpr (Finset.mem_inter.mp hv).2⟩
      · exact fun eq => different (f.injective eq)
    · simpa only [← Finset.map_inter,Finset.card_map] using split.small
    · intro u v ul ur vr vl edge
      exact split.edges ((member u left).mpr ul) (fun h => ur ((member u right).mp h))
        ((member v right).mpr vr) (fun h => vl ((member v left).mp h)) (f.map_rel_iff.mpr edge)
  · intro split
    refine ⟨Finset.map_subset_map.mpr split.left_subset,
      Finset.map_subset_map.mpr split.right_subset,?_,?_,?_,?_,?_,?_⟩
    · rw [← Finset.map_union,split.cover]
    · simpa only [Finset.card_map] using split.left_strict
    · simpa only [Finset.card_map] using split.right_strict
    · intro u hu v hv different
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hu).1
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hv).1
      apply f.map_rel_iff.mpr
      apply split.clique
      · exact Finset.mem_inter.mpr ⟨ha,(member a right).mp (Finset.mem_inter.mp hu).2⟩
      · exact Finset.mem_inter.mpr ⟨hb,(member b right).mp (Finset.mem_inter.mp hv).2⟩
      · exact fun eq => different (congrArg f eq)
    · simpa only [← Finset.map_inter,Finset.card_map] using split.small
    · intro u v ul ur vr vl edge
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp ul
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp vr
      exact split.edges ha (fun h => ur ((member a right).mpr h)) hb
        (fun h => vl ((member b left).mpr h)) (f.map_rel_iff.mp edge)

theorem atom_map_iff {s : Finset V} :
    IsAtom H (s.map f.toEmbedding) ↔ IsAtom G s := by
  constructor
  · intro atomic ⟨left,right,split⟩
    exact atomic ⟨left.map f.toEmbedding,right.map f.toEmbedding,(split_map_iff f).mpr split⟩
  · intro atomic ⟨left,right,split⟩
    obtain ⟨l,_,hl⟩ := Finset.subset_map_iff.mp split.left_subset
    obtain ⟨r,_,hr⟩ := Finset.subset_map_iff.mp split.right_subset
    subst left right
    exact atomic ⟨l,r,(split_map_iff f).mp split⟩

theorem maximal_map_iff {ambient s : Finset V} :
    IsMaximalAtom H (ambient.map f.toEmbedding) (s.map f.toEmbedding) ↔
      IsMaximalAtom G ambient s := by
  constructor
  · intro maximum
    refine ⟨Finset.map_subset_map.mp maximum.1,(atom_map_iff f).mp maximum.2.1,?_⟩
    intro t st ta atomic
    have eq := maximum.2.2 (t.map f.toEmbedding) (Finset.map_subset_map.mpr st)
      (Finset.map_subset_map.mpr ta) ((atom_map_iff f).mpr atomic)
    exact Finset.map_injective f.toEmbedding eq
  · intro maximum
    refine ⟨Finset.map_subset_map.mpr maximum.1,(atom_map_iff f).mpr maximum.2.1,?_⟩
    intro t st ta atomic
    obtain ⟨u,inside,rfl⟩ := Finset.subset_map_iff.mp ta
    have eq := maximum.2.2 u (Finset.map_subset_map.mp st) inside ((atom_map_iff f).mp atomic)
    exact congrArg (Finset.map f.toEmbedding) eq

theorem recognized_map (baseG : Finset V → Prop) (baseH : Finset W → Prop)
    (transport : ∀ s, baseG s → baseH (s.map f.toEmbedding))
    {ambient : Finset V} (recognized : Recognized G baseG ambient) :
    Recognized H baseH (ambient.map f.toEmbedding) := by
  intro s atom
  obtain ⟨t,inside,eq⟩ := Finset.subset_map_iff.mp atom.1
  subst s
  apply transport t
  apply recognized t
  refine ⟨inside,(atom_map_iff f).mp atom.2.1,?_⟩
  intro u tu ua atomic
  have same := atom.2.2 (u.map f.toEmbedding) (Finset.map_subset_map.mpr tu)
    (Finset.map_subset_map.mpr ua) ((atom_map_iff f).mpr atomic)
  exact Finset.map_injective f.toEmbedding same

end
end FourColor.CliqueAtomEmbeddings
