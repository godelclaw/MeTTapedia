import Mettapedia.Combinatorics.WitnessRigidity.LatticePackingThreshold

/-!
# The canonical packing and directed perturbations

A certificate for each principal ideal suffices. The measures of these
ideals determine all atom weights by finite inversion.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LatticePacking
open Finset
open scoped Classical

variable {X V M : Type*} [Lattice X] [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

noncomputable section

variable {s t t' : Finset X} {d : X → Finset V} {b b' : V → M} {w w' : X → M}

def cdf (t : Finset X) (w : X → M) (x : X) := ∑ y ∈ t with y ≤ x, w y

structure Canonical (s : Finset X) (d : X → Finset V)
    (b : V → M) (t : Finset X) (w : X → M) : Prop where
  pack : Packing s d b t w
  chain : ∀ x ∈ t, ∀ y ∈ t, x ≤ y ∨ y ≤ x
  cert : ∀ x, ∃ c : Finset V,
    Hits (s.filter (· ≤ x)) d c ∧ cdf t w x = ∑ v ∈ c, b v

theorem canonical (hs : Closed s) (hd : Compatible d)
    (he : ∀ x ∈ s, (d x).Nonempty) (hb : ∀ v, 0 ≤ b v) :
    ∃ (t : Finset X) (w : X → M), Canonical s d b t w := by
  obtain ⟨t,w,hp,hst,h⟩ := simultaneous hs hd he b hb
  refine ⟨t,w,hp,hst.chain,fun x => ?_⟩
  obtain ⟨c,hc,heq⟩ := h (· ≤ x) ⟨fun h1 h2 => h1.trans h2, fun h1 h2 => sup_le h1 h2⟩
  exact ⟨c,hc.hits,heq⟩

theorem Canonical.best (h : Canonical s d b t w) (h' : Packing s d b t' w') (x : X) :
    cdf t' w' x ≤ cdf t w x := by
  obtain ⟨c,hc,hval⟩ := h.cert x
  rw [hval]
  exact (h'.restrict _).bound hc

theorem Canonical.unique (h : Canonical s d b t w) (h' : Canonical s d b t' w') :
    atom t w = atom t' w' :=
  unique_atoms fun x => le_antisymm (h'.best h.pack x) (h.best h'.pack x)

def Shift (b b' : V → M) (ε : M) : Prop :=
  ∀ c : Finset V, ∑ v ∈ c, b v ≤ (∑ v ∈ c, b' v) + ε

theorem Canonical.shift {ε : M} (h : Canonical s d b t w) (h' : Packing s d b' t' w')
    (he : Shift b' b ε) (x : X) : cdf t' w' x ≤ cdf t w x + ε := by
  obtain ⟨c,hc,hval⟩ := h.cert x
  rw [hval]
  exact ((h'.restrict _).bound hc).trans (he c)

omit [IsOrderedAddMonoid M] in
theorem Shift.nonneg {ε : M} (h : Shift b b' ε) : 0 ≤ ε := by
  simpa using h ∅

theorem Shift.of_support (b b' : V → M) (r : Finset V) (hr : ∀ v ∉ r, b v ≤ b' v) :
    Shift b b' (∑ v ∈ r, max (b v - b' v) 0) := by
  intro c
  rw [add_comm,← sub_le_iff_le_add,← sum_sub_distrib]
  calc
    _ ≤ ∑ v ∈ c, max (b v - b' v) 0 := sum_le_sum fun _ _ => le_max_left _ _
    _ = ∑ v ∈ c ∩ r, max (b v - b' v) 0 := by
      symm
      exact sum_subset inter_subset_left fun v hv h =>
        max_eq_right (sub_nonpos.mpr (hr v fun hvr => h (mem_inter.mpr ⟨hv,hvr⟩)))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => le_max_right _ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.LatticePacking
