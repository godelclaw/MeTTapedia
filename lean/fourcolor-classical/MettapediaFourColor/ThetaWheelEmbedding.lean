import MettapediaFourColor.ThetaWheelOccurrence

/-!
# Supplying a coupled-rim occurrence inside a larger graph

An induced copy preserves the reconstruction data when all neighbours
of its active vertices remain in that copy. Other vertices of the copy,
including its free ports, may have arbitrary further attachments.
This is a condition on actual incidences, independent of colouring.
-/

namespace FourColor.ThetaWheelEmbedding

open SimpleGraph ThetaWheelOccurrence

noncomputable section

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  (P : Data G) (e : G ↪g H)

def cluster : Set W := e '' P.cluster

theorem cluster_connected : (H.induce (cluster P e)).Connected := by
  let f : G.induce P.cluster →g H.induce (cluster P e) := {
    toFun := fun v => ⟨e v.val,⟨v.val,v.property,rfl⟩⟩
    map_rel' := fun edge => e.map_rel_iff.mpr edge }
  apply P.cluster_connected.map f
  rintro ⟨w,v,hv,same⟩
  exact ⟨⟨v,hv⟩,Subtype.ext same⟩

def petal : ThetaWheelListRepair.graph P.p P.q ↪g H where
  toFun i := e (P.petal i)
  inj' := e.injective.comp P.petal.injective
  map_rel_iff' := e.map_rel_iff.trans P.petal.map_rel_iff

theorem active_image (v : V) : e v ∈ Set.range (petal P e) ↔ v ∈ P.active := by
  constructor
  · rintro ⟨i,same⟩
    exact ⟨i,e.injective same⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,rfl⟩

/-- Geometric supply is compositional when no new neighbour is attached
to an active vertex. The free ports themselves remain unrestricted. -/
def occurrence
    (complete : ∀ i w, H.Adj (e (P.petal i)) w → ∃ v, e v = w) : Data H where
  p := P.p
  q := P.q
  petal := petal P e
  cluster := cluster P e
  active_inside := fun i => ⟨P.petal i,P.active_inside i,rfl⟩
  cluster_connected := cluster_connected P e
  rigid_independent := by
    rintro _ ⟨v,hv,rfl⟩ outside_v _ ⟨w,hw,rfl⟩ outside_w edge
    exact P.rigid_independent v hv
      (fun h => outside_v ((active_image P e v).mpr h)) w hw
      (fun h => outside_w ((active_image P e w).mpr h))
      (e.map_rel_iff.mp edge)
  upper_free := fun i => e (P.upper_free i)
  lower_free := fun i => e (P.lower_free i)
  upper_free_outside := by
    rintro i ⟨v,hv,same⟩
    exact P.upper_free_outside i ((e.injective same) ▸ hv)
  lower_free_outside := by
    rintro i ⟨v,hv,same⟩
    exact P.lower_free_outside i ((e.injective same) ▸ hv)
  upper_free_adj := fun i => e.map_rel_iff.mpr (P.upper_free_adj i)
  lower_free_adj := fun i => e.map_rel_iff.mpr (P.lower_free_adj i)
  junction_ports := by
    intro b w edge outside
    obtain ⟨v,rfl⟩ := complete (.inl b) w edge
    exact ⟨v,P.junction_ports b v (e.map_rel_iff.mp edge)
      (fun h => outside ((active_image P e v).mpr h)),rfl⟩
  upper_ports := by
    intro i w edge outside
    obtain ⟨v,rfl⟩ := complete (.inr (.inl i)) w edge
    rcases P.upper_ports i v (e.map_rel_iff.mp edge)
      (fun h => outside ((active_image P e v).mpr h)) with inside | rfl
    · exact Or.inl ⟨v,inside,rfl⟩
    · exact Or.inr rfl
  lower_ports := by
    intro i w edge outside
    obtain ⟨v,rfl⟩ := complete (.inr (.inr i)) w edge
    rcases P.lower_ports i v (e.map_rel_iff.mp edge)
      (fun h => outside ((active_image P e v).mpr h)) with inside | rfl
    · exact Or.inl ⟨v,inside,rfl⟩
    · exact Or.inr rfl

end
end FourColor.ThetaWheelEmbedding
