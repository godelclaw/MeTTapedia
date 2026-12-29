import MettapediaFourColor.LocalPortRaySupply

/-! # Transferring along a branch of the induced graph of fives -/

namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Ray
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
open FourColor.Augment.Local.Port.Height.Flood (Fives)
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {d : ℕ} [NeZero d] {W : Type} {G : SimpleGraph W} {R : Data G}
  {b c h p q t u v x y z : W} {s : Finset W} {r : Fin d → W}
variable [Fintype W] [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)

def Closed (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) :=
  ∀ ⦃q h⦄, q ∈ s → G.Adj q h → h ∉ s → 6 ≤ G.degree h

def Clear (R : Data G) (s : Finset W) :=
  ∀ ⦃q⦄, q ∈ s → ∀ ⦃w : Fin 5 → W⦄, RimAt R q w →
    w 0 ∈ s → w 1 ∈ s → w 2 ∈ s → False

def Fork (G : SimpleGraph W) (s : Finset W) (q : W) :=
  3 ≤ (spokesIn G s q).card

/-- An edge in no marked triangle with a branch at the other end, or a triangle
with a branch at both other corners. -/
def Served (G : SimpleGraph W) (s : Finset W) (p : W) :=
  p ∈ s ∧ ∃ q ∈ s, G.Adj p q ∧ Fork G s q ∧
    ∀ x ∈ s, G.Adj p x → G.Adj q x → Fork G s x

variable (sub : s ⊆ Fives G) (closed : Closed G s) (clear : Clear R s)
omit [Fintype W] [G.LocallyFinite] in
theorem Fork.third (f : Fork G s q) (x y : W) :
    ∃ z ∈ s, G.Adj q z ∧ z ≠ x ∧ z ≠ y := by
  classical
  by_contra! no
  have b : spokesIn G s q ⊆ {x,y} := by
    intro z m
    obtain ⟨a,h⟩ := mem_spokesIn.mp m
    by_cases v : z = x
    · simp [v]
    simp [no z a h v]
  have h := Finset.card_le_card b
  have k := Finset.card_insert_le x ({y} : Finset W)
  rw [Finset.card_singleton] at k
  unfold Fork at f
  omega

omit [Fintype W] [G.LocallyFinite] in
theorem Fork.flanks {w : Fin 5 → W} (f : Fork G s q) (m : q ∈ s)
    (o : RimAt R q w) (a : w 0 ∉ s) (cl : Clear R s) :
    w 1 ∈ s ∧ w 4 ∈ s := by
  have all (i j k l : Fin 5) (b : w i ∉ s)
      (rest : ∀ t, t = 0 ∨ t = i ∨ t = j ∨ t = k ∨ t = l) : w l ∈ s := by
    obtain ⟨z,mz,qz,u,v⟩ := f.third (w j) (w k)
    obtain ⟨u',rfl⟩ := o.covers qz
    rcases rest u' with e|e|e|e|e
    · exact (a (e ▸ mz)).elim
    · exact (b (e ▸ mz)).elim
    · exact (u (congrArg w e)).elim
    · exact (v (congrArg w e)).elim
    · exact e ▸ mz
  constructor
  · by_contra b
    exact cl m (o.add 2) (all 1 3 4 2 b (by decide)) (all 1 2 4 3 b (by decide))
      (all 1 2 3 4 b (by decide))
  by_contra b
  exact cl m (o.add 1) (all 4 2 3 1 b (by decide)) (all 4 1 3 2 b (by decide))
    (all 4 1 2 3 b (by decide))

include geo sub closed clear
theorem reach (m : p ∈ s) (n : q ∈ s) (f : Fork G s q) (e : G.Adj p q)
    (out : h ∉ s) (a : G.Adj p h) (b : G.Adj q h) : h ∈ places G s p := by
  have eq := (Finset.mem_filter.mp (sub n)).2
  obtain ⟨w,o,rfl⟩ := RimAt.around geo eq b
  obtain ⟨v,u⟩ := f.flanks n o out clear
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,closed n b out,m,a.symm,q,n,?_⟩
  by_cases t : p = w 1
  · exact ⟨w 4,u,b.symm,(o.edge geo.triangular 4).symm,e,o.spoke 4,
      fun l => (by decide : (1:Fin 5) ≠ 4) (o.dist (t.symm.trans l))⟩
  exact ⟨w 1,v,b.symm,o.edge geo.triangular 0,e,o.spoke 1,t⟩

theorem two (a : Served G s p) : 2 ≤ (places G s p).card := by
  obtain ⟨m,q,n,e,f,z⟩ := a
  obtain ⟨w,o,rfl⟩ := RimAt.around geo (Finset.mem_filter.mp (sub m)).2 e
  have b : w 1 ∈ s → w 4 ∉ s := fun l k => clear m (o.add 4) k n l
  have l : G.Adj (w 0) (w 1) := o.edge geo.triangular 0
  have k : G.Adj (w 0) (w 4) := (o.edge geo.triangular 4).symm
  have a1 (v : w 1 ∉ s) := reach geo sub closed clear m n f e v (o.spoke 1) l
  have a4 (v : w 4 ∉ s) := reach geo sub closed clear m n f e v (o.spoke 4) k
  apply Finset.one_lt_card.mpr
  by_cases u : w 1 ∈ s
  · have out : w 2 ∉ s := clear m o n u
    exact ⟨_,a4 (b u),_,reach geo sub closed clear m u (z _ u (o.spoke _) l)
      (o.spoke 1) out (o.spoke 2) (o.edge geo.triangular 1),
      fun t => (by decide : (4 : Fin 5) ≠ 2) (o.dist t)⟩
  by_cases v : w 4 ∈ s
  · have out : w 3 ∉ s := fun t => clear m (o.add 3) t v n
    exact ⟨_,a1 u,_,reach geo sub closed clear m v (z _ v (o.spoke _) k)
      (o.spoke 4) out (o.spoke 3) (o.edge geo.triangular 3).symm,
      fun t => (by decide : (1 : Fin 5) ≠ 3) (o.dist t)⟩
  exact ⟨_,a1 u,_,a4 v,fun t => (by decide : (1 : Fin 5) ≠ 4) (o.dist t)⟩

def missed (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) :=
  (Fives G).filter (fun p => ¬Served G s p)

theorem bound : deficit G s ≤ 2 * (missed G s).card := by
  have e : 2 * (missed G s).card = ∑ p ∈ Fives G, if ¬Served G s p then 2 else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_comm]
    rfl
  rw [e]
  apply Finset.sum_le_sum
  intro p _
  split
  · exact Nat.sub_le 2 _
  next h => have := two geo sub closed clear (not_not.mp h); omega

theorem clusters (e : Euler G) (small : (missed G s).card < 12) : Row R s := by
  have := bound geo sub closed clear
  exact supply geo e sub (by omega)

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Ray
