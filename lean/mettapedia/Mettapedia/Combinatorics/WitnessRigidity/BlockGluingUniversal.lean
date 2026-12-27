import Mettapedia.Combinatorics.WitnessRigidity.BlockGluingSelector

/-!
# A complete test of gluing on every finite request network

The negative certificate uses identical nonzero weights on just two
answers per request. It rules out even a single supported solution.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BlockGluing
open Finset TournamentOrder Quantile
open scoped Classical

universe u
variable {A : Type u} {I K M : Type*} {E : K → A → A → Prop}
variable [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

variable [Fintype A]

def Glues (E : K → A → A → Prop) (m : M) : Prop :=
  ∀ (I : Type u) [Fintype I] (G : I → I → K → Prop) (μ : I → A → M),
    Rows (A := fun _ : I => A) μ m → Local E G μ m →
    Admits (A := fun _ : I => A) (Agrees E G) μ m

def Selects (E : K → A → A → Prop) (m : M) : Prop :=
  ∀ (I : Type u) [Fintype I] (G : I → I → K → Prop) (μ : I → A → M),
    Rows (A := fun _ : I => A) μ m → Local E G μ m →
    ∃ x, Agrees E G x ∧ ∀ i, 0 < μ i (x i)

omit [Fintype A] in
theorem supported {G : I → I → K → Prop} {μ : I → A → M} {m : M} (hm : 0 < m)
    (h : Admits (A := fun _ : I => A) (Agrees E G) μ m) :
    ∃ x, Agrees E G x ∧ ∀ i, 0 < μ i (x i) := by
  obtain ⟨s,w,hs,hh⟩ := h
  obtain ⟨x,hx,hn⟩ := exists_ne_zero_of_sum_ne_zero (hs.total.trans_ne hm.ne')
  exact ⟨x,hh x hx,hs.support hx ((hs.nn x hx).lt_of_ne hn.symm)⟩

theorem Glues.selects {m : M} (h : Glues E m) (hm : 0 < m) : Selects E m := by
  intro I _ G μ hμ hl
  exact supported hm (h I G μ hμ hl)

theorem Selects.accepts {d : M} (he : ∀ k, Equivalence (E k))
    (h : Selects E (d+d)) (hd : 0 < d) : ∃ q, Accepts E q := by
  obtain ⟨q,hq,hp⟩ := h (Node A) _ _ (two_rows hd.le) (link_coupled he hd.le)
  refine ⟨q,?_,hq⟩
  intro s
  specialize hp s
  by_contra hn
  simp [two,hn] at hp

theorem common_glues {m : M} (he : ∀ k, Equivalence (E k)) (hm : 0 ≤ m)
    (hc : Common (Blocks E)) : Glues E m := by
  intro I _ G μ hμ hl
  exact (joint_iff_local he hc hμ hm).mpr hl

theorem glues_iff {d : M} (he : ∀ k, Equivalence (E k)) (hd : 0 < d) :
    Glues E (d+d) ↔ Common (Blocks E) :=
  ⟨fun h => (common_iff_accepts he).mpr
    ((h.selects (add_pos hd hd)).accepts he hd),common_glues he (add_nonneg hd.le hd.le)⟩

theorem selects_iff {d : M} (he : ∀ k, Equivalence (E k)) (hd : 0 < d) :
    Selects E (d+d) ↔ Common (Blocks E) :=
  ⟨fun h => (common_iff_accepts he).mpr (h.accepts he hd),
    fun h => ((glues_iff he hd).mpr h).selects (add_pos hd hd)⟩

/-- The order on the answer set is the exact universal condition. If it fails,
the network of unordered pairs witnesses failure at every positive half-mass. -/
theorem obstruction {d : M} (he : ∀ k, Equivalence (E k)) (hd : 0 < d)
    (hn : ¬ Common (Blocks E)) :
    Rows (A := fun _ : Node A => A) (two d) (d+d) ∧ Local E (Link E) (two d) (d+d) ∧
    EqualBlocks E (Link E) (two d) ∧ (¬ ∃ q, Accepts E q) ∧
    ¬ Admits (A := fun _ : Node A => A) (Agrees E (Link E)) (two d) (d+d) := by
  have ha := mt (common_iff_accepts he).mpr hn
  have hl := link_coupled he hd.le
  exact ⟨two_rows hd.le,hl,hl.equal he,ha,mt (accepts_of_law hd) ha⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.BlockGluing
