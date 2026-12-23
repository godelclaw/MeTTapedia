import Mettapedia.Combinatorics.WitnessRigidity.CurvedNeighbor

/-!
# All matched vertical columns lie on their square lines
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Curved
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace Twins Anisotropic
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I} {e : F} {α β : Form Y}

variable [Fintype I]

theorem on_vertical_of (nz : E B i i ≠ 0) (p : Test d L B) (s : signs c)
    (l : Link (D L B c) i j) (ne : e ≠ 0) (o : D L B c j = e • D L B c i)
    (g : E B i j = -(e • E B i i)) : E B i i ∈ VSpace L B c := by
  obtain ⟨t,q⟩ := Submodule.mem_span_singleton.mp (in_line_of nz p s l ne o g)
  have n : t ≠ 0 := by
    intro u
    apply l.nz
    rw [← q,u,zero_smul]
  exact (Submodule.smul_mem_iff _ n).mp (q.symm ▸ vmem L B c i)

theorem radial_chart_of (nz : E B i i ≠ 0) (p : Test d L B) (s : signs c)
    (l : Link (D L B c) i j) (v : E B i i ∈ RSpace L B c) :
    ∃ e α β, Chart d L B c i j e α β := by
  obtain ⟨t,n,g⟩ := l.rel
  refine ⟨t,Mixed.chart p s l (Mixed.equal p s l) n g ?_⟩
  intro u
  exact nz (Submodule.disjoint_def.mp (NormalSpace.disjoint p s) _ v
    (on_vertical_of nz p s l n g u))

theorem matched_of (nz : E B i i ≠ 0) (p : Test d L B) (s : signs c)
    (l : Link (D L B c) i j) : D L B c i ∈ Submodule.span F {E B i i} := by
  rcases NormalSpace.square p s i with m|m
  · obtain ⟨t,u,v,h⟩ := radial_chart_of nz p s l m
    obtain ⟨k,f,q⟩ := witness_of_chart h nz
      (fun _ x _ _ y z => (Mixed.equal p x y).symm.trans z)
      (fun _ _ y z => radial_chart_of (z.symm ▸ nz) p s y (z.symm ▸ m))
    exact (no_witness h q).elim
  obtain ⟨t,n,g⟩ := l.rel
  exact in_line_of nz p s l n g (Mixed.orientation p s l nz (Mixed.equal p s l) n g m)

theorem line_of (nz : E B i i ≠ 0) (p : Test d L B) (s : signs c) :
    D L B c i ∈ Submodule.span F {E B i i} := by
  by_contra v
  let U := Submodule.span F {E B i i}
  have inactive (x : Word I) (a : signs x) (t : D L B x i ∉ U) : A L B x i = 0 := by
    by_contra n
    have d : D L B x i ≠ 0 := fun h => t (h.symm ▸ U.zero_mem)
    obtain ⟨j,l⟩ := (p.pattern a).match_of_both i d n
    exact t (matched_of nz p a l)
  have m (t : F) : A L B (rise c i t) i = 0 := by
    apply inactive _ (rise_signs s i t)
    rw [rise_D]
    intro h
    have u : t • E B i i ∈ U := U.smul_mem t (Submodule.subset_span (Set.mem_singleton _))
    exact v ((U.add_mem_iff_left u).mp h)
  have g := radial_sum L B c i
  rw [inactive c s v,m,m,zero_add,zero_add] at g
  exact nz (neg_eq_zero.mp g.symm)

theorem on_vertical (nz : Nonzero B) (p : Test d L B) (s : signs c)
    (l : Link (D L B c) i j) (ne : e ≠ 0) (o : D L B c j = e • D L B c i)
    (g : E B i j = -(e • E B i i)) : E B i i ∈ VSpace L B c :=
  on_vertical_of (nz i) p s l ne o g

theorem radial_chart (nz : Nonzero B) (p : Test d L B) (s : signs c)
    (l : Link (D L B c) i j) (v : E B i i ∈ RSpace L B c) :
    ∃ e α β, Chart d L B c i j e α β :=
  radial_chart_of (nz i) p s l v

theorem matched (nz : Nonzero B) (p : Test d L B) (s : signs c)
    (l : Link (D L B c) i j) : D L B c i ∈ Submodule.span F {E B i i} :=
  matched_of (nz i) p s l

theorem line (nz : Nonzero B) (p : Test d L B) (s : signs c) (i : I) :
    D L B c i ∈ Submodule.span F {E B i i} :=
  line_of (nz i) p s

end Mettapedia.Combinatorics.WitnessRigidity.Curved
