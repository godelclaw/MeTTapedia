import MettapediaFourColor.LocalCrossDigits

/-!
# The obstruction on actual rows
-/
namespace FourColor.Augment.Local.Port.Door.Twins
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
open Node Place
noncomputable section
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {s o t : V} {u z : W} {p q r : Field (Place V) (Place W)}

def site (s o t : V) (z : W) : Hook → Node (Place V) (Place W) :=
  ![axis 0,axis 1,axis 2,axis 3,axis 4,axis 5,axis 6,axis 7,axis 8,axis 9,
    up left,up right,up (peg s),up (peg o),up (peg t),down (peg z)]

theorem apart (edge : G.Adj s o) (ok : Valid (Band G s t) (Band H u z) r) :
    ApartOn (r.all ∘ site s o t z) := by
  obtain ⟨stem,north,south⟩ := ok
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o₁,o₂,o₃,o₄,o₅,o₆,o₇⟩ := stem
  obtain ⟨l₁,l₂,l₃,l₄,l₅,l₆,l₇,l₈,L,N⟩ := north
  obtain ⟨_,_,_,_,_,_,g₁,g₂,_⟩ := south
  simp only [ApartOn,wire,List.forall_mem_cons,List.not_mem_nil,false_implies,
    forall_const,and_true]
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o₁,o₂,o₃,o₄,o₅,o₆,o₇,l₁,l₂,l₃,l₄,l₅,l₆,l₇,l₈,
    (L s).1,(L s).2,(L o).1,(L o).2,(L t).1,(L t).2,N edge,g₁,g₂⟩

theorem point {σ : Perm} (m : Changes σ p r) (j : Node (Place V) (Place W)) :
    r.all j = p.all j ∨ r.all j = σ (p.all j) := by
  cases j with
  | axis i => exact m.1 i
  | up i => exact m.2.1 i
  | down i => exact m.2.2 i

theorem hold_all (edge : G.Adj s o) (a : Cap (Band G s t)) (b : Cap (Band H u z))
    (ok : Valid (Band G s t) (Band H u z) p) (eq : Closed p) (zero : p.stem 0 = 0)
    (test : Stuck (p.all ∘ site s o t z)) {σ : Perm}
    (good : Valid (Band G s t) (Band H u z) r) (m : Changes σ p r) :
    Closed r := by
  rcases possibilities_of σ with fix|invol|fwd|bwd
  · have x := m.1 0
    have y := m.1 1
    unfold Closed at eq ⊢
    rw [zero] at x
    rw [← eq,zero] at y
    simp only [fix,or_self] at x y
    exact x.trans y.symm
  · exact hold a b ⟨ok,good,σ,invol,m⟩ eq
  · exact test σ fwd _ (apart edge good) (fun i => point m _)
  have cut := apart edge good
  refine σ.symm.injective (test σ.symm bwd (σ.symm ∘ r.all ∘ site s o t z) ?_ ?_)
  · intro j h e
    exact cut j h (σ.symm.injective e)
  intro j
  simp only [Function.comp_apply]
  rcases point m (site s o t z j) with l|l
  · exact .inr (congrArg σ.symm l)
  exact .inl (σ.symm_apply_eq.mpr l)

end

end FourColor.Augment.Local.Port.Door.Twins
