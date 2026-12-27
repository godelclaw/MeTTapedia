import MettapediaFourColor.StraightPoleAcross

/-!
# Three consecutive pentagons force a second companion
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

def Sparse (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ ⦃p a b c d⦄, G.degree p = 5 →
    G.Adj p a → G.Adj p b → G.Adj p c → G.Adj p d →
    G.degree a = 5 → G.degree b = 5 → G.degree c = 5 → G.degree d = 5 →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False

def Fan (G : SimpleGraph W) [G.LocallyFinite] (v : W) :=
  ∃ p q r, G.Adj v p ∧ G.Adj v q ∧ G.Adj v r ∧ G.Adj p q ∧ G.Adj p r ∧ q ≠ r ∧
    G.degree p = 5 ∧ G.degree q = 5 ∧ G.degree r = 5

def Fork (G : SimpleGraph W) [G.LocallyFinite] (v : W) :=
  ∃ w z, PartnerOf G v w ∧ PartnerOf G v z ∧ w ≠ z

variable (cov : Covered G)
include geo cov

omit cov in
theorem behind_fan (sparse : Sparse G) (high : 7 ≤ G.degree v)
    (pv : G.Adj v p) (qv : G.Adj v q) (rv : G.Adj v r)
    (pq : G.Adj p q) (pr : G.Adj p r) (qr : q ≠ r)
    (dp : G.degree p = 5) (dq : G.degree q = 5) (dr : G.degree r = 5)
    (s : Behind G v p w) (t : Behind G v q w) (u : Behind G v r w) : False := by
  have far : ¬G.Adj w p := by
    intro wp
    have wq := Classical.byContradiction fun h =>
      behind_next geo t qv pv pq.symm dq h wp
    have wr := Classical.byContradiction fun h =>
      behind_next geo u rv pv pr.symm dr h wp
    exact s.1.1 (unique_middle geo dp pv wp pq pr qr qv rv wq wr)
  have wq := behind_next geo s pv qv pq dp far
  have wr := behind_next geo s pv rv pr dp far
  obtain ⟨a,da,ap,aq,aw⟩ := behind_edge geo s t pv qv pq dp dq far
  obtain ⟨b,db,bp,br,bw⟩ := behind_edge geo s u pv rv pr dp dr far
  have ab : a ≠ b := by
    rintro rfl
    have eq := unique_middle geo dp pv ap pq pr qr qv rv aq br
    rw [eq] at high
    omega
  exact sparse dp pq pr ap.symm bp.symm dq dr da db qr
    (fun e => wq (e.symm ▸ aw.symm)) (fun e => wq (e.symm ▸ bw.symm))
    (fun e => wr (e.symm ▸ aw.symm)) (fun e => wr (e.symm ▸ bw.symm)) ab

theorem fan_blocked (sparse : Sparse G) (high : 7 ≤ G.degree v)
    (only : Only G v w) (fan : Fan G v) : False := by
  obtain ⟨p,q,r,pv,qv,rv,pq,pr,qr,dp,dq,dr⟩ := fan
  exact behind_fan geo sparse high pv qv rv pq pr qr dp dq dr
    (behind_only cov only pv dp) (behind_only cov only qv dq) (behind_only cov only rv dr)

theorem companion (pv : G.Adj v p) (dp : G.degree p = 5) : ∃ w, PartnerOf G v w := by
  let e : G.Dart := ⟨(p,v),pv.symm⟩
  let z := WheelNeighborhood.neighbor R e (2 : Fin 5)
  have pz : G.Adj p z := WheelNeighborhood.adjacent R e _
  have far : ¬G.Adj v z := fun a => absurd
    ((WheelNeighborhood.rim_adj_iff R e geo.triangular geo.cyclic (n := 5)
      dp (by decide) geo.triangle_facial 0 2).mp a) (by decide +kernel)
  by_cases low : G.degree z ≤ 6
  · obtain ⟨y,h,d⟩ := cov dp pz low
    exact ⟨y,fun eq => far (eq.symm ▸ h.symm),d,.cons pv (.cons pz (.cons h .nil)),by simp⟩
  have ne : v ≠ z := fun h =>
    (show (0 : Fin 5) ≠ 2 by decide) (WheelNeighborhood.neighbor_injective R e geo.cyclic
      (n := 5) dp (by decide) (a₁ := 0) (a₂ := 2) h)
  exact ⟨z,ne,Nat.lt_of_not_ge low,.cons pv (.cons pz .nil),by simp⟩

theorem fan_fork (sparse : Sparse G) (high : 7 ≤ G.degree v) (fan : Fan G v) :
    Fork G v := by
  have exact_fan := fan
  obtain ⟨p,_,_,e,_,_,_,_,_,f,_⟩ := exact_fan
  obtain ⟨w,h⟩ := companion geo cov e f
  by_contra no
  exact fan_blocked geo cov sparse high ⟨h,fun y a => Classical.byContradiction
    fun ne => no ⟨y,w,a,h,ne⟩⟩ fan

end
end FourColor.Augment.Local.Straight.Surround
