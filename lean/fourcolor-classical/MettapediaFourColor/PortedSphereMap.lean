import MettapediaFourColor.PortedSphereAssembly
import MettapediaFourColor.CappedAnnulusMap

/-! # Literal simultaneous quotients of independently inserted disks -/

namespace FourColor.PortedSphereAssembly

open SimpleGraph AnnularCapData PortedSphereData
set_option backward.isDefEq.respectTransparency false

variable (M : PortedSphereData.Certified) {A B : Port → CapData}
  (P : (p : Port) → CappedAnnulus.CapMap (A p) (B p))

def project : Vertex M A → Vertex M B
  | .inl u => .inl u
  | .inr ⟨p,v⟩ => child M B p ((P p).value false v)

theorem project_surjective : Function.Surjective (project M P) := by
  rintro (u | ⟨p,v⟩)
  · exact ⟨.inl u,rfl⟩
  · obtain ⟨w,same⟩ := (P p).surjective false v
    exact ⟨child M A p w,congrArg (child M B p) same⟩

theorem project_sound (u v : Vertex M A) (edge : (graph M A).Adj u v) :
    project M P u = project M P v ∨ (graph M B).Adj (project M P u) (project M P v) := by
  rcases u with u | ⟨p,u⟩
  · rcases v with v | ⟨q,v⟩
    · exact Or.inr edge
    · obtain ⟨c,rfl,attached⟩ := edge
      exact Or.inr ⟨c,rfl,(P q).attach_sound false v c attached⟩
  · rcases v with v | ⟨q,v⟩
    · obtain ⟨c,rfl,attached⟩ := edge
      exact Or.inr ⟨c,rfl,(P p).attach_sound false u c attached⟩
    · by_cases same : p = q
      · subst q
        rcases (P p).edge_sound false u v ((child_adj M A p u v).mp edge) with joined | kept
        · exact Or.inl (congrArg (child M B p) joined)
        · exact Or.inr ((child_adj M B p _ _).mpr kept)
      · simp only [graph,adjacent,dite_eq_right same] at edge

theorem project_complete (u v : Vertex M B) (edge : (graph M B).Adj u v) :
    ∃ x y : Vertex M A, (graph M A).Adj x y ∧ project M P x = u ∧ project M P y = v := by
  rcases u with u | ⟨p,u⟩
  · rcases v with v | ⟨q,v⟩
    · exact ⟨.inl u,.inl v,edge,rfl,rfl⟩
    · obtain ⟨c,rfl,attached⟩ := edge
      obtain ⟨w,source,same⟩ := (P q).attach_complete false v c attached
      exact ⟨.inl (M.ring q c),child M A q w,⟨c,rfl,source⟩,rfl,
        congrArg (child M B q) same⟩
  · rcases v with v | ⟨q,v⟩
    · obtain ⟨c,rfl,attached⟩ := edge
      obtain ⟨w,source,same⟩ := (P p).attach_complete false u c attached
      exact ⟨child M A p w,.inl (M.ring p c),⟨c,rfl,source⟩,
        congrArg (child M B p) same,rfl⟩
    · by_cases same : p = q
      · subst q
        obtain ⟨x,y,source,hx,hy⟩ := (P p).edge_complete false u v
          ((child_adj M B p u v).mp edge)
        exact ⟨child M A p x,child M A p y,(child_adj M A p x y).mpr source,
          congrArg (child M B p) hx,congrArg (child M B p) hy⟩
      · simp only [graph,adjacent,dite_eq_right same] at edge

theorem exact_map : (graph M A).map (project M P) = graph M B := by
  ext u v
  constructor
  · rintro ⟨different,x,y,edge,hx,hy⟩
    rcases project_sound M P x y edge with joined | kept
    · exact (different (hx.symm.trans (joined.trans hy))).elim
    · simpa only [hx,hy] using kept
  · intro edge
    obtain ⟨x,y,lifted,hx,hy⟩ := project_complete M P u v edge
    exact ⟨edge.ne,x,y,lifted,hx,hy⟩

end FourColor.PortedSphereAssembly
