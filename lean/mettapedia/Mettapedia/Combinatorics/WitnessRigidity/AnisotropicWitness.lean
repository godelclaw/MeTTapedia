import Mettapedia.Combinatorics.WitnessRigidity.AnisotropicReduce

/-!
# The common square is visible from a singleton
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Anisotropic
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace Twins
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I} {e : F} {α β : Form Y}

variable [Fintype I]

structure Witness (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (c : Word I) (i j k : I) (μ : Form Y) : Prop where
  left : k ≠ i
  right : k ≠ j
  kill : VSpace L B c ≤ μ.ker
  square : μ (E B i i) = 1
  active : μ (A L B c k) ≠ 0
  only : ∀ l, l ≠ k → μ (A L B c l) = 0

theorem witness_of_chart (h : Chart d L B c i j e α β) (nz : E B i i ≠ 0)
    (closed : ∀ ⦃x⦄, signs x → ∀ ⦃k l⦄, Link (D L B x) k l →
      E B k k = E B i i → E B l l = E B i i)
    (charts : ∀ ⦃k l⦄, Link (D L B c) k l → E B k k = E B i i →
      ∃ s u w, Chart d L B c k l s u w) :
    ∃ k μ, Witness L B c i j k μ := by
  have n : E B i i ∉ VSpace L B c := fun x => nz
    (Submodule.disjoint_def.mp (NormalSpace.disjoint h.test h.signs) _ h.member x)
  obtain ⟨f,v,nf,best⟩ := reduce (A L B c) _ n
  obtain ⟨k,eq,hk⟩ := detect_class_of_closed h.test h.signs closed nf v
  have z : D L B c k = 0 := by
    by_contra x
    have a : A L B c k ≠ 0 := fun t => hk (by rw [t,map_zero])
    obtain ⟨l,m⟩ := (h.test.pattern h.signs).match_of_both k x a
    obtain ⟨s,u,w,q⟩ := charts m eq
    have y : u (E B k k) = 0 := congrArg Prod.fst q.zero.1
    rw [eq] at y
    refine best u q.ker k q.x hk (fun t o => q.u t ?_ ?_) y
    · exact fun g => hk (g ▸ o)
    intro g
    apply hk
    rw [(h.test.pattern h.signs).same m,← g]
    exact o
  have l : k ≠ i := fun t => h.link.nz (t ▸ z)
  have m : k ≠ j := fun t => h.link.symm.nz (t ▸ z)
  obtain ⟨g,b,o,u⟩ := single h.test h.signs z
  have q := best g b k o hk (fun t a => u t (fun p => hk (p ▸ a)))
  let x := (g (E B i i))⁻¹
  refine ⟨k,x • g,l,m,?_,?_,?_,?_⟩
  · intro y hy
    change (x • g) y = 0
    simp [show g y = 0 from b hy]
  · exact inv_mul_cancel₀ q
  · simp [x,o,q]
  intro t w
  simp [u t w]

theorem witness (r : Regular B) (h : Chart d L B c i j e α β) :
    ∃ k μ, Witness L B c i j k μ :=
  witness_of_chart h (r.nz i) (fun _ s _ _ l g => (r.same h.test s l).symm.trans g)
    (fun _ _ l _ => chart r h.test h.signs l)

end Mettapedia.Combinatorics.WitnessRigidity.Anisotropic
