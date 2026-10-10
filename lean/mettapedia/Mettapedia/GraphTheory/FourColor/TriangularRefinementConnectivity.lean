import Mettapedia.GraphTheory.FourColor.TriangularRefinementFaces

/-!
# Connectivity supplied by literal triangular refinement

Every elementary triangle has an actual path to its cell's original
corner. Every coarse edge lifts to a fine edge between its two cells.
Consequently coarse walks lift through the constructor, rather than
assuming that the fine map is connected.
-/

namespace Mettapedia.GraphTheory.FourColor.TriangularRefinementConnectivity

open TriangularRefinement TriangularCellSubdivision TriangularRefinementFaces
open GoertzelV24FaceDualConnectedness

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {C : Type} (A : Coarse C)

/-- The graph of the original cell attachments, before refinement. -/
def coarseGraph : SimpleGraph C where
  Adj c c' := ∃ s : Fin 3, (A.mate (c,s)).1 = c'
  symm := ⟨by
    rintro c c' ⟨s,rfl⟩
    refine ⟨(A.mate (c,s)).2,?_⟩
    simpa only [Prod.eta] using congrArg Prod.fst (A.involutive (c,s))⟩
  loopless := ⟨by
    rintro c ⟨s,h⟩
    exact A.separate (c,s) h⟩

variable [Fintype C] [DecidableEq C] {k : ℕ} [NeZero k]

abbrev primal := rotationPrimalGraph (map (k := k) A)

def root (c : C) : Vertex C k := (c,up k 0 0 (by have := NeZero.pos k; omega))

theorem adjacent_phi (d : TriangularRefinement.Dart C k) :
    (primal A).Adj ((map A).vertOf d) ((map A).vertOf ((map A).phi d)) :=
  ⟨d,rfl,((map A).vert_phi_eq_vert_alpha d).symm⟩

theorem down_to_up (c : C) (i j : ℕ) (h : i+j+1 < k) :
    (primal A).Reachable (c,down k i j h) (c,up k i j (by omega)) := by
  have step := adjacent_phi A (c,(down k i j h,2))
  rw [phi_down_two] at step
  exact step.reachable

/-- Two original fine edges lower the first coordinate by one. -/
theorem up_lower_first (c : C) (i j : ℕ) (h : i+1+j < k) :
    (primal A).Reachable (c,up k (i+1) j h) (c,up k i j (by omega)) := by
  have step := adjacent_phi A (c,(up k (i+1) j h,2))
  rw [phi_up_two A c _ _ _ (by omega)] at step
  simpa only [map_vert,Nat.add_sub_cancel] using
    step.reachable.trans (down_to_up A c i j (by omega))

/-- Two original fine edges lower the second coordinate by one. -/
theorem up_lower_second (c : C) (i j : ℕ) (h : i+(j+1) < k) :
    (primal A).Reachable (c,up k i (j+1) h) (c,up k i j (by omega)) := by
  have step := adjacent_phi A (c,(up k i (j+1) h,0))
  rw [phi_up_zero A c _ _ _ (by omega)] at step
  simpa only [map_vert,Nat.add_sub_cancel] using
    step.reachable.trans (down_to_up A c i j (by omega))

theorem up_to_root (c : C) (i j : ℕ) (h : i+j < k) :
    (primal A).Reachable (c,up k i j h) (root (k := k) c) := by
  induction i generalizing j with
  | zero =>
    induction j with
    | zero => exact .rfl
    | succ j ih =>
      exact (up_lower_second A c 0 j h).trans (ih (by omega))
  | succ i ih =>
    exact (up_lower_first A c i j h).trans (ih j (by omega))

/-- Cell connectivity is proved on every actual elementary triangle. -/
theorem cell_to_root (c : C) (t : Triangle k) :
    (primal A).Reachable (c,t) (root (k := k) c) := by
  rcases t with ⟨⟨b,i,j⟩,bound⟩
  cases b
  · have h : i.val+j.val < k := by simpa using bound
    exact up_to_root A c i.val j.val h
  · have h : i.val+j.val+1 < k := by simpa using bound
    exact (down_to_up A c i.val j.val h).trans
      (up_to_root A c i.val j.val (by omega))

theorem same_cell (c : C) (t u : Triangle k) :
    (primal A).Reachable (c,t) (c,u) :=
  (cell_to_root A c t).trans (cell_to_root A c u).symm

/-- A coarse step crosses the literal boundary mate of its first segment. -/
theorem coarse_step {c c' : C} (step : (coarseGraph A).Adj c c') :
    (primal A).Reachable (root (k := k) c) (root (k := k) c') := by
  rcases step with ⟨s,rfl⟩
  have cross : (primal A).Adj (c,(boundaryDart s (0 : Fin k)).1)
      ((A.mate (c,s)).1,(boundaryDart (A.mate (c,s)).2 (reverse (0 : Fin k))).1) := by
    refine ⟨(c,boundaryDart s 0),rfl,?_⟩
    simp only [map_alpha,flip_boundary,map_vert]
  exact (same_cell A c _ _).trans
    (cross.reachable.trans (same_cell A (A.mate (c,s)).1 _ _))

theorem lift_coarse_walk {c c' : C} (walk : (coarseGraph A).Walk c c') :
    (primal A).Reachable (root (k := k) c) (root (k := k) c') := by
  induction walk with
  | nil => exact .rfl
  | cons step tail ih => exact (coarse_step A step).trans ih

/-- No fine connectedness hypothesis is needed: coarse paths lift through
the literal cell constructor at every positive frequency. -/
theorem connected (coarse_connected : (coarseGraph A).Connected) :
    (primal (k := k) A).Connected where
  nonempty := ⟨root A.outer⟩
  preconnected := by
    rintro ⟨c,t⟩ ⟨c',t'⟩
    obtain ⟨walk⟩ := coarse_connected.preconnected c c'
    exact (cell_to_root A c t).trans
      ((lift_coarse_walk A walk).trans (cell_to_root A c' t').symm)

theorem vertexRotationCyclic : VertexRotationCyclic (map (k := k) A) := by
  intro d e same
  rcases (map_cubic3 A).fiber d e same.symm with h | h | h
  · rw [h]
  · rw [h]
    exact (Equiv.Perm.SameCycle.refl _ _).apply_right
  · rw [h]
    exact (Equiv.Perm.SameCycle.refl _ _).apply_right.apply_right

theorem isCubic : (map (k := k) A).IsCubic := by
  rintro ⟨c,t⟩
  have star : (map A).dartsAt (c,t) =
      Finset.univ.image (fun s : Fin 3 => (c,(t,s))) := by
    ext ⟨c',t',s'⟩
    simp only [RotationSystem.dartsAt,Finset.mem_filter,Finset.mem_univ,
      true_and,map_vert,Finset.mem_image]
    constructor
    · intro same
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact ⟨s',rfl⟩
    · rintro ⟨s,same⟩
      exact (congrArg (fun d : TriangularRefinement.Dart C k => (d.1,d.2.1)) same).symm
  rw [star,Finset.card_image_of_injective]
  · simp
  · intro a b same
    exact congrArg (fun d : TriangularRefinement.Dart C k => d.2.2) same

end
end Mettapedia.GraphTheory.FourColor.TriangularRefinementConnectivity
