import MettapediaFourColor.P2Conditional
import MettapediaFourColor.DiamondConfigurations
import MettapediaFourColor.LocalPreembedding

/-! # Transporting a certified internal pentagon pair through an exact map realization -/

namespace FourColor.P2Conditional

open Hypermap ConfigurationTable

/-- A complete map realization transports the actual common edge, both face
periods, and both kernel memberships into the reference configuration. -/
theorem kernelP2_of_realization {cf : Config} {n : ℕ} [NeZero n]
    {table : Data n} {point : Fin n}
    (realization : Realization (cfmap cf) table point) (d : Fin n)
    (inner : table.map.Kernel (table.map.cpring point).reverse d)
    (other : table.map.Kernel (table.map.cpring point).reverse (table.map.edge d))
    (first : table.map.arity d = 5)
    (second : table.map.arity (table.map.edge d) = 5) : KernelP2 cf := by
  have numbered_ring : (cfring cf).map realization.numbering =
      (table.map.cpring point).reverse := by
    change ((cfmap cf).cpring.reverse).map realization.numbering = _
    rw [List.map_reverse, realization.ring]
  have kernel (u : (cfmap cf).Dart) :
      table.map.Kernel (table.map.cpring point).reverse (realization.numbering u) ↔
        (cfmap cf).map.Kernel (cfring cf) u := by
    rw [← numbered_ring, ← realization.map_eq]
    exact kernel_relabel _ _ _ _
  have edge (u : (cfmap cf).Dart) :
      realization.numbering ((cfmap cf).map.edge u) =
        table.map.edge (realization.numbering u) := by
    rw [← realization.map_eq, Hypermap.relabel_edge]
  have arity (u : (cfmap cf).Dart) :
      table.map.arity (realization.numbering u) = (cfmap cf).map.arity u := by
    rw [← realization.map_eq, arity_relabel]
  let u := realization.numbering.symm d
  have hu : realization.numbering u = d := realization.numbering.apply_symm_apply d
  refine ⟨u, (kernel u).mp ?_, (kernel _).mp ?_, ?_, ?_⟩
  · rwa [hu]
  · rwa [edge, hu]
  · rwa [← arity, hu]
  · rwa [← arity, edge, hu]

open DiamondConfigurations ConfigurationFaceGraph

private theorem arity001 (d : Fin 42) : table001.map.arity d = degree001 (vertex001 d) := by
  have rep (v : Fin 10) : table001.map.arity (representative001 v) = degree001 v := by
    have length := congrArg List.length (faceOrbit001 v)
    simpa [faceCycle, length_orbitList, Hypermap.arity] using length.symm
  exact (table001.map.arity_cface (faces001.same_face d)).trans (rep _)

private theorem kernel001 {d : Fin 42}
    (fresh : ∀ r ∈ ring001.reverse, vertex001 r ≠ vertex001 d) :
    table001.map.Kernel ring001.reverse d := by
  rintro ⟨r, member, same⟩
  exact fresh r member (congr_of_sameCycle faces001.vertex_face same).symm

/-- Configuration 1 has a genuine internal P2. Its previously checked
rotation-system realization is reused; no colouring-repair certificate is
needed to exclude this configuration under P2. -/
theorem kernelP2_cf001 : KernelP2 cf001 := by
  apply kernelP2_of_realization realization001 40
  · rw [cpring001]
    exact kernel001 (by decide +kernel)
  · rw [cpring001]
    exact kernel001 (by decide +kernel)
  · rw [arity001]
    decide +kernel
  · rw [arity001]
    decide +kernel

/-- The exact configuration quiz, in any ambient minimal map, is excluded
without using configuration 1's independent reducibility proof. -/
theorem no_fit_cf001 (law : P2Law)
    (right : (cfquiz cf001).IsQuizR)
    {D : Type} [Finite D] {G : Hypermap D}
    (minimal : G.MinimalCounterExample) (x : D) : ¬ G.Fitqz x (cfquiz cf001) :=
  no_fit_kernelP2 law kernelP2_cf001 right minimal x

end FourColor.P2Conditional
