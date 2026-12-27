import Mettapedia.Combinatorics.WitnessRigidity.SchurFiveDistance

/-!
# The distinct factor would have to be a plane code in general position
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem Shortest.line_small (p : Shortest o w A B C D E)
    (inj : Function.Injective (column A)) (hx : x ∈ A) (nz : x i ≠ 0) :
    (supp x)ᶜ.card ≤ 2 := by
  obtain ⟨n,r,b,d,_⟩ := p.equalities
  have det : Detect A (supp x)ᶜ i := by
    refine ⟨x,mem_cut.mpr ⟨hx,fun _ m => ?_⟩,nz⟩
    exact not_not.mp (mt mem_supp.mpr (mem_compl.mp m))
  have small : (supp x)ᶜ.card ≤ 4 := by
    have low := p.shape.line (s := (supp x)ᶜ) (Nat.le_of_lt_succ ((detect_rank det).trans_le r.le))
    unfold directions at low
    rwa [card_image_of_injOn inj.injOn] at low
  have right : Shortest o w A D E B C := p.right.left.last.right
  have le := p.split.support_bound p.ne hx
  rw [(p.pair_distance inj).keeps (s := supp x) (by omega),(right.pair_distance inj).keeps (s := supp x) (by omega),b,d] at le
  have count := card_add_card_compl (supp x)
  omega

theorem Shortest.plane (p : Shortest o w A B C D E) (inj : Function.Injective (column A)) :
    Plane A univ := by
  have r : dim A univ = 3 := (dim_univ _).trans p.equalities.2.1
  refine ⟨?_,r⟩
  intro s st size
  have two := general_one (t := univ) p.a.one inj.injOn
  by_cases small : s.card ≤ 2
  · exact two s st small
  by_contra nf
  have low : dim A s < dim A univ := by
    have le := dim_card A s
    unfold Free at nf
    omega
  obtain ⟨i,_,x,hx,nz⟩ := extend_one low
  obtain ⟨m,z⟩ := mem_cut.mp hx
  have sub : s ⊆ (supp x)ᶜ :=
    fun j hj => mem_compl.mpr (fun k => mem_supp.mp k (z j hj))
  exact small ((card_le_card sub).trans (p.line_small inj m nz))

theorem Shortest.impossible (p : Shortest o w A B C D E) : False := by
  obtain ⟨P,Q,R,S,T,q,inj⟩ := p.simple
  obtain ⟨n,_,h,_,r⟩ := q.equalities
  have d : Distance (Q*R) univ 3 :=
    fun _ m nz => le_trans (by decide : 3 ≤ 5) (q.pair_distance inj _ m nz)
  have g := (q.plane inj).gap (n := 3) q.a.full (q.b.full.mul q.c.full)
    (by rw [dim_univ,h]) d (by rw [card_univ,n]; decide) (mem_univ o) q.a.spike
  rw [dim_univ,r] at g
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
