import Mettapedia.Combinatorics.WitnessRigidity.GaussianDualTurn

/-!
# A point missed at one end belongs to the corresponding plane at the other
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianDual
open AddMonoidAlgebra Complex PhaseChoice GaussianTerm GaussianStar GaussianRay Finset
open scoped Classical

variable {F G : Frame} {y z v : Row} {i j k : Idx} {S : Finset Row} {u : Term}

theorem Turn.back (t : Turn F G v u) (m : MatchTop F v) (f : Full F S)
    (p : y ∈ S) (g : Gap (upside v y) k) : Hits y k := by
  obtain ⟨d,a⟩ := top (t.full f) (mem_image_of_mem _ p) g
  have r := m.deg k
  rw [t.small,upside_deg,t.large] at d
  have cs : F.D+(1 : Term).deg = u.deg := by simp [t.same]
  rw [t.large,t.small,t.center,t.side,turn_coeff cs,turn_coeff (r.trans t.same),
    sub_self,sub_self,Term.phase_one,mul_one,upside_phase] at a
  have h : F.C.coeff 0 = (F.A k).coeff 0 * (-(y k)).phase := by
    apply mul_right_cancel₀ u.nz
    rw [Term.phase_neg]
    have c := mul_inv_cancel₀ (v k).nz
    linear_combination a - ((F.A k).coeff 0*u.phase*(y k).phase)*c
  have e := GaussianTerm.First.unit F.center.start (F.side k).start h
  rw [Term.phase_neg] at e
  exact Term.ext (by rw [Term.deg_neg,Term.deg_one]; omega) (neg_eq_iff_eq_neg.mp e)

structure Pairing (F G : Frame) (S : Finset Row) (v : Row) : Prop where
  left : Full F S
  right : Full G (S.image (upside v))
  forward : ∀ {y k}, y ∈ S → Gap y k → Hits (upside v y) k
  back : ∀ {y k}, y ∈ S → Gap (upside v y) k → Hits y k
  degree : ∀ k, F.d k + (v k).deg = F.D
  large : G.D = F.D
  small : G.d = F.d

theorem pairing (f : Full F S) : ∃ G v, Pairing F G S v := by
  obtain ⟨v,m⟩ := matching f
  obtain ⟨G,u,t⟩ := m.turn
  exact ⟨G,v,f,t.full f,m.hit f,t.back m f,m.deg,t.large,t.small⟩

namespace Pairing

theorem gap (d : Pairing F G S v) (k : Idx) : ∃ y ∈ S, Gap (upside v y) k := by
  obtain ⟨z,p,h⟩ := d.right.gap k
  obtain ⟨y,b,rfl⟩ := mem_image.mp p
  exact ⟨y,b,h⟩

theorem ne_one (d : Pairing F G S v) (k : Idx) : v k ≠ 1 := by
  obtain ⟨y,p,h⟩ := d.left.gap k
  intro e
  have a := upside_hit.mp (d.forward p h)
  exact h.1 k (a.trans (congrArg Neg.neg e))

theorem joint (d : Pairing F G S v) (k : Idx) :
    ∃ i, ∃ y ∈ S, Hits y k ∧ Hits (upside v y) i := by
  obtain ⟨w,q,g⟩ := d.gap k
  obtain ⟨y,b,t,n⟩ := d.left.another k w
  by_contra! h
  have miss : Miss (upside v y) := fun i => h i y b t
  obtain ⟨i,z⟩ := miss.gap (d.right.ok _ (mem_image_of_mem _ b))
  have e := d.left.one_hit b (d.back b z) t
  subst i
  exact n (upside_injective v (z.only g (d.right.ok _ (mem_image_of_mem _ b))
    (d.right.ok _ (mem_image_of_mem _ q))))

end Pairing

end Mettapedia.Combinatorics.WitnessRigidity.GaussianDual
