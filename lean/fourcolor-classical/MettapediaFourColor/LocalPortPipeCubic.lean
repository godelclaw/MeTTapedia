import MettapediaFourColor.LocalPortPipeIncidence

/-!
# Cubicity by counting incidences

Every vertex has three explicit incidences. The edge count leaves
room for no others.
-/
namespace FourColor.Augment.Local.Port.Pipe
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 4096
variable {n : ℕ} {u : Node n} {x y z : Sym2 (Node n)}

structure Triple (u : Node n) (x y z : Sym2 (Node n)) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  first : x ∈ (graph n).incidenceFinset u
  second : y ∈ (graph n).incidenceFinset u
  third : z ∈ (graph n).incidenceFinset u

theorem Triple.lower (t : Triple u x y z) : 3 ≤ (graph n).degree u := by
  rw [← card_incidenceFinset_eq_degree]
  have sub : ({x,y,z} : Finset _) ⊆ (graph n).incidenceFinset u := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact t.first
    · exact t.second
    exact t.third
  simpa [t.xy,t.xz,t.yz] using Finset.card_le_card sub

theorem named {i : Index n} (m : u ∈ name i) :
    name i ∈ (graph n).incidenceFinset u := by
  rw [mem_incidenceFinset]
  exact ⟨edge i,m⟩

theorem triple (s : Site n) : Triple (atNode s) (name (prongs s).1)
    (name (prongs s).2.1) (name (prongs s).2.2) := by
  obtain ⟨a,b,c⟩ := apart_prongs s
  obtain ⟨x,y,z⟩ := meet s
  exact ⟨name_inj.ne a,name_inj.ne b,name_inj.ne c,named x,named y,named z⟩

theorem inner_end (n : ℕ) : Triple (P 0) (gap n)
    (name ((labels n).pent 0)) (name ((labels n).pent 4)) := by
  refine ⟨(separate _).symm,(separate _).symm,name_inj.ne ?_,?_,named ?_,named ?_⟩
  · exact fun h => (show (0 : Fin 5) ≠ 4 by decide) (Sum.inl.inj h)
  · rw [mem_incidenceFinset]
    exact ⟨cut n,Sym2.mem_mk_left _ _⟩
  · exact Sym2.mem_mk_left _ _
  exact Sym2.mem_mk_right (P 4) (P 0)

theorem outer_end (n : ℕ) : Triple (T 0) (gap n)
    (name ((labels n).turn 0)) (name ((labels n).turn 10)) := by
  refine ⟨(separate _).symm,(separate _).symm,name_inj.ne ?_,?_,named ?_,named ?_⟩
  · simp [labels]
  · rw [mem_incidenceFinset]
    exact ⟨cut n,Sym2.mem_mk_right _ _⟩
  · exact Sym2.mem_mk_left _ _
  exact Sym2.mem_mk_right (T 10) (T 0)

theorem edge_count (n : ℕ) : (graph n).edgeFinset.card = 18 * n + 33 := by
  have b : gap n ∉ Finset.univ.image name := by
    intro m
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp m
    exact separate i e
  rw [graph_edges,Finset.card_insert_of_notMem b, Finset.card_image_of_injective _ name_inj]
  simp [Index,Mouth,Column,Fintype.card_prod]
  omega

theorem vertex_count (n : ℕ) : Fintype.card (Node n) = 12 * n + 22 := by
  simp [Node,Column,Fintype.card_prod]
  omega

theorem cubic (u : Node n) : (graph n).degree u = 3 := by
  have lb (v : Node n) : 3 ≤ (graph n).degree v := by
    by_cases h : v = P 0
    · exact h.symm ▸ (inner_end n).lower
    by_cases k : v = T 0
    · exact k.symm ▸ (outer_end n).lower
    obtain ⟨s,rfl⟩ := cover ⟨h,k⟩
    exact (triple s).lower
  have e : ∑ _v : Node n, 3 = ∑ v, (graph n).degree v := by
    refine Eq.trans ?_ (Eq.trans (graph n).sum_degrees_eq_twice_card_edges.symm ?_)
    · rw [edge_count,Finset.sum_const,Finset.card_univ,vertex_count,smul_eq_mul]
      omega
    exact Finset.sum_congr rfl fun v _ => degree_instance_independent v _ _
  exact ((Finset.sum_eq_sum_iff_of_le fun v _ => lb v).mp e u (Finset.mem_univ _)).symm

end
end FourColor.Augment.Local.Port.Pipe
