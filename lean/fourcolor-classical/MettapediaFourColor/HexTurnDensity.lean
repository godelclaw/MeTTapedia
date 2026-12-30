import MettapediaFourColor.HexTurnFlags

/-!
# A numerical test for a full system of triangles
-/
namespace FourColor.HexTurn.Net
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {D : V → Prop} {l : V → F2}


variable [Fintype V] (G D)

theorem triple_count (tr : Triples G D) :
    flags G D D D = 2 * marks D := by
  rw [marks,mul_comm,← smul_eq_mul,← Finset.sum_const,Finset.sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases a : D x
  · rw [ite_eq_left a]
    obtain ⟨p,q,e,h⟩ := tr x a
    have read (y z : V) :
        hit G x y z (D x ∧ D y ∧ D z) =
        (if y = p then if z = q then 1 else 0 else 0) +
        (if y = q then if z = p then 1 else 0 else 0) := by
      have u := (h _).mpr (Or.inl rfl)
      have v := (h _).mpr (Or.inr rfl)
      by_cases i : y = p ∨ y = q
      · by_cases j : z = p ∨ z = q
        · rcases i with he|he <;> rcases j with hz|hz <;> subst y z <;>
            simp [hit,e,e.symm,e.ne,e.ne.symm,a,u.1,u.2,v.1,v.2,u.1.symm,v.1.symm]
        have stop : hit G x y z (D x ∧ D y ∧ D z) = 0 :=
          ite_eq_right (fun k => j ((h z).mp ⟨k.2.2.1.symm,k.2.2.2.2.2⟩))
        simp [stop,(not_or.mp j).1,(not_or.mp j).2]
      have stop : hit G x y z (D x ∧ D y ∧ D z) = 0 :=
        ite_eq_right (fun k => i ((h y).mp ⟨k.1,k.2.2.2.2.1⟩))
      simp [stop,(not_or.mp i).1,(not_or.mp i).2]
    simp_rw [read,Finset.sum_add_distrib,← ite_sum_zero]
    simp
  simp [a,hit]

theorem double_count (link : ∀ x, Link G x) (tr : Triples G D) :
    flags G D D allSites = 4 * marks D := by
  rw [marked_edges G link,marks,mul_comm 4,← smul_eq_mul,← Finset.sum_const,Finset.sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases a : D x
  · obtain ⟨p,q,e,h⟩ := tr x a
    have t : (univ.filter fun y => G.Adj x y ∧ D y) = {p,q} := by
      ext w
      simp [h w]
    rw [t,Finset.card_pair e.ne]
  simp [a]

theorem all_neighbours (x : V) [G.LocallyFinite] (B : V → Prop) (b : ∀ y, B y) :
    (univ.filter fun y => G.Adj x y ∧ B y).card = G.degree x := by
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext
  simp [b]

theorem single_count [G.LocallyFinite] (link : ∀ x, Link G x) (deg : ∀ x, D x → G.degree x = 5) :
    flags G D allSites allSites = 10 * marks D := by
  rw [marked_edges G link,marks,mul_comm 10,← smul_eq_mul,← Finset.sum_const,Finset.sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases a : D x
  · rw [all_neighbours G x allSites (fun _ => trivial),deg x a]
  simp [a]

theorem total_count [DecidableRel G.Adj] (link : ∀ x, Link G x) :
    flags G allSites allSites allSites = 2 * Fintype.card G.Dart := by
  rw [marked_edges G link,G.dart_card_eq_sum_degrees,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [all_neighbours G x allSites (fun _ => trivial)]
  simp only [allSites,ite_true,mul_eq_mul_left_iff,OfNat.ofNat_ne_zero,or_false]
  exact G.degree_instance_independent x _ _

variable [DecidableRel G.Adj]

/-- Every uncovered triangle contributes six ordered triples. -/
theorem density (deg : ∀ x, D x → G.degree x = 5)
    (link : ∀ x, Link G x) (tr : Triples G D) :
    20 * marks D + flags G (¬D ·) (¬D ·) (¬D ·) = 2 * Fintype.card G.Dart := by
  have eq := inclusion G D
  rw [total_count G link,double_count G D link tr,single_count G D link deg,
    triple_count G D tr] at eq
  omega

variable [DecidableEq V]
  (rot : SimpleGraphDartRotation.Data G) (sph : SphericalSixStarSupply.Sphere G rot)

include sph

theorem covers_iff (deg : ∀ x, D x → G.degree x = 5)
    (link : ∀ x, Link G x) (tr : Triples G D) :
    Covered G D ↔ 3 * Fintype.card V ≤ 5 * marks D + 6 := by
  have h := density G D deg link tr
  have h' := dart_count rot sph
  rw [← gaps G D]
  omega

theorem dense_colourable (deg : ∀ x, D x → G.degree x = 5)
    (link : ∀ x, Link G x) (tr : Triples G D)
    (bound : 3 * Fintype.card V ≤ 5 * marks D + 6) : G.Colorable 4 :=
  tiled_colourable rot sph deg link tr ((covers_iff G D rot sph deg link tr).mpr bound)

/-- If the packing fails to tile the sphere there are at least
two uncovered triangles. Each has six orderings. -/
theorem twelve_flags (deg : ∀ x, D x → G.degree x = 5)
    (link : ∀ x, Link G x) (tr : Triples G D) (openFace : ¬ Covered G D) :
    5 * marks D + 9 ≤ 3 * Fintype.card V ∧ 12 ≤ flags G (¬D ·) (¬D ·) (¬D ·) := by
  obtain ⟨p⟩ := panels (packed_of_triples deg (fun x _ => link x) tr)
  have sm : 5 * marks D + 6 < 3 * Fintype.card V :=
    lt_of_not_ge (mt (covers_iff G D rot sph deg link tr).mpr openFace)
  have h := density G D deg link tr
  have h' := dart_count rot sph
  have three : marks D = Fintype.card (Face G D) * 3 := by
    simpa only [Marks,Fintype.card_prod,Fintype.card_fin,Fintype.card_subtype,marks]
      using (Fintype.card_congr p.equiv).symm
  rw [three] at h sm ⊢
  omega

end
end FourColor.HexTurn.Net
