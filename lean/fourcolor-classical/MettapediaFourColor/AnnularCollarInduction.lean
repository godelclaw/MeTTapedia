import MettapediaFourColor.AnnularCollarReassociation

/-!
# Repeated supplied collar reduction through arbitrary annular length

The geometric class is specified by a cap and a triangular annulus.
Every length at least three rows supplies the actual two-row collar.
Reconstruction preserves the entire earlier field. Two small base graphs
therefore suffice for each independently prescribed opposite cap.
-/

namespace FourColor.AnnularCollar

open SimpleGraph CappedAnnulus Mettapedia.GraphTheory.FourColor
set_option backward.isDefEq.respectTransparency false

noncomputable section

abbrev Band (A : CapData) (n : ℕ) := CappedAnnulus.graph A CoupledCapTemplates.collapsed n

def waveProject (A : CapData) (n : ℕ) :
    Long A n → CappedAnnulus.Vertex A CoupledCapTemplates.collapsed n :=
  rightProject projection A n ∘ fromLong A n

private theorem iso_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (E : G ≃g H) : G.map E = H := by
  ext u v
  constructor
  · rintro ⟨_,x,y,edge,rfl,rfl⟩
    exact E.map_rel_iff.mpr edge
  · intro edge
    exact ⟨edge.ne,E.symm u,E.symm v,E.symm.map_rel_iff.mpr edge,
      E.apply_symm_apply u,E.apply_symm_apply v⟩

theorem wave_map (A : CapData) (n : ℕ) :
    (Band A (n+2)).map (waveProject A n) = Band A n := by
  have reindex : (Band A (n+2)).map (fromLong A n) = source A n :=
    iso_map (reassociation A n).symm
  rw [waveProject,← SimpleGraph.map_map,reindex]
  exact CappedAnnulus.right_map projection A n

theorem step (A : CapData) (n : ℕ) (field : (Band A n).Coloring Color) :
    ∃ full : (Band A (n+2)).Coloring Color,
      (∀ v : CappedAnnulus.Cap A, full (.inl (.inl v)) = field (.inl (.inl v))) ∧
      ∀ i : Row n, ∀ c : Column,
        full (.inr (i.castAdd 2,c)) = field (.inr (i,c)) := by
  obtain ⟨short,fixed⟩ := normalization A n field
  let E := reassociation A n
  let full := short.comp E.symm.toHom
  have observed (v : Short A n) : full (E v) = short v := by
    change short (E.symm (E v)) = short v
    rw [E.symm_apply_apply]
  refine ⟨full,?_,?_⟩
  · intro v
    exact (observed (.inl (.inl v))).trans
      (fixed (.inl (.inl v)) (by change ¬False; trivial))
  · intro i c
    exact (observed (.inr (i,c))).trans
      (fixed (.inr (i,c)) (by change ¬False; trivial))

theorem renewed_guards (A : CapData) (n : ℕ) :
    SphericalSixStarSupply.Sphere (Band A (n+2))
      (CappedAnnulus.rotation A CoupledCapTemplates.collapsed (n+2)) ∧
    SphericalSixStarSupply.Sphere (Band A n)
      (CappedAnnulus.rotation A CoupledCapTemplates.collapsed n) ∧
    Hypermap.PlanarBridgelessPlainPrecubic (clusterData.rightCarrier A n).dual ∧
    Nat.card (clusterData.RightDart A n) < Nat.card (Band A (n+2)).Dart ∧
    Nat.card (Band A (n+2)).Dart = Nat.card (Band A n).Dart+192 := by
  have native := native_geometry A n
  have collar_darts := CappedAnnulus.dart_balance A certified n
  have long_darts := CappedAnnulus.dart_balance A CoupledCapTemplates.collapsed (n+2)
  rw [CappedAnnulus.vertex_count] at collar_darts long_darts
  change Nat.card (source A n).Dart+12 = 6*(A.size+41+16*(n+1)) at collar_darts
  change Nat.card (Band A (n+2)).Dart+12 = 6*(A.size+9+16*(n+2+1)) at long_darts
  have same : Nat.card (source A n).Dart = Nat.card (Band A (n+2)).Dart := by omega
  exact ⟨CappedAnnulus.sphere _ _ _,CappedAnnulus.sphere _ _ _,native.1,
    by simpa only [same] using native.2,by rw [← same]; exact dart_decrease A n⟩

abbrev Seeds (A : CapData) := (r : Fin 2) → (Band A r.val).Coloring Color

/-- The actual opposite-cap colouring is carried through every wave.
The two base inputs are complete graph colourings, not boundary marginals. -/
theorem iterate (A : CapData) (seeds : Seeds A) (n : ℕ) :
    ∃ full : (Band A n).Coloring Color,
      ∀ v : CappedAnnulus.Cap A,
        full (.inl (.inl v)) = seeds ⟨n%2,Nat.mod_lt _ (by decide)⟩ (.inl (.inl v)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨seeds 0,fun _ => rfl⟩
    | succ n =>
      cases n with
      | zero => exact ⟨seeds 1,fun _ => rfl⟩
      | succ m =>
        obtain ⟨field,kept⟩ := ih m (by omega)
        obtain ⟨full,fixed,_rows⟩ := step A m field
        refine ⟨full,fun v => (fixed v).trans ?_⟩
        rw [kept]
        have parity : m%2 = (m+2)%2 := by omega
        exact congrArg (fun r : Fin 2 => seeds r (.inl (.inl v))) (Fin.ext parity)

theorem unbounded (A : CapData) (bound : ℕ) :
    ∃ n, bound < Fintype.card (CappedAnnulus.Vertex A CoupledCapTemplates.collapsed n) :=
  CappedAnnulus.unbounded A CoupledCapTemplates.collapsed bound

end
end FourColor.AnnularCollar
