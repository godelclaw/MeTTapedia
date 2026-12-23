import Mettapedia.Combinatorics.WitnessRigidity.ChordCycle

/-!
# Linear readings that distinguish the derivative classes
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Chord
open scoped Classical
open Finset Module Cross Cross.Ternary Turn
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ : Form Y} {i j : I} {c : Word I}

omit [DecidableEq I] in
theorem read_ne {u v : Y} (p : along u v) (f : Form Y) (n : f v ≠ 0) : f u ≠ 0 := by
  obtain ⟨a,m,rfl⟩ := p
  rw [map_smul,smul_eq_mul]
  exact mul_ne_zero m n

omit [DecidableEq I] in
theorem read_zero {u v : Y} (p : along u v) (f : Form Y) (e : f v = 0) : f u = 0 := by
  obtain ⟨a,_,rfl⟩ := p
  rw [map_smul,e,smul_zero]

variable [Fintype I]

theorem pick {P : Submodule F Y} {v : I → P} (ind : LinearIndependent F v) (k : I) :
    ∃ f : Form Y, ∀ j, f (v j) = unit j k := by
  obtain ⟨g,e⟩ := LinearMap.exists_leftInverse_of_injective
    (Fintype.linearCombination F v) (LinearMap.ker_eq_bot.mpr ind.fintypeLinearCombination_injective)
  obtain ⟨f,h⟩ := ((coord k).comp g).exists_extend
  refine ⟨f,fun j => ?_⟩
  have t : g (v j) = unit j := by
    simpa [unit,Fintype.linearCombination_apply_single] using LinearMap.congr_fun e (unit j)
  exact (LinearMap.congr_fun h (v j)).trans (congrArg (fun x : I → F => x k) t)

structure Probes (a v : I → Y) : Prop where
  vertical : ∀ i, v i ≠ 0 → ∃ f : Form Y, f (v i) ≠ 0 ∧ ∀ j, ¬along (v j) (v i) → f (v j) = 0
  radial : ∀ i, a i ≠ 0 → ∃ f : Form Y, f (a i) ≠ 0 ∧ ∀ j, f (v j) = 0

theorem probes (p : Test d L B) (s : signs c) : Probes (A L B c) (D L B c) := by
  obtain ⟨u,T,ind,r,h⟩ := rigidity d L B p.sep c s (p.cap c s)
  let J := (jacobian L B c).rangeRestrict
  let w := select u (radial J c) (vertical J)
  have loc (i) (n : D L B c i ≠ 0) :
      ∃ k, u k = false ∧ along (D L B c i) (w k : Y) := by
    obtain ⟨k,g,⟨t,a,e⟩,_⟩ := locate ind r h (i := i)
      (fun z => n (congrArg Subtype.val z))
    exact ⟨k,g,t,a,congrArg Subtype.val e⟩
  have one (i) : ∃ f : Form Y, f (w i) ≠ 0 ∧ ∀ k, k ≠ i → f (w k) = 0 := by
    obtain ⟨f,a⟩ := pick ind i
    exact ⟨f,by rw [show f (w i) = _ from a i];simp [unit],fun k n => by
      rw [show f (w k) = _ from a k];simp [unit,n.symm]⟩
  constructor
  · intro i n
    obtain ⟨k,_,b⟩ := loc i n
    obtain ⟨f,q,z⟩ := one k
    refine ⟨f,read_ne b f q,fun j e => ?_⟩
    by_cases m : D L B c j = 0
    · rw [m,map_zero]
    obtain ⟨l,_,g⟩ := loc j m
    exact read_zero g f (z l (fun t => e (g.trans (t.symm ▸ b.symm))))
  intro i n
  have a : ∃ k, u k = true ∧ A L B c i = (w k : Y) := by
    cases t : u i
    · have b : D L B c i ≠ 0 := by
        intro e
        apply ind.ne_zero i
        simp only [select,t]
        exact Subtype.ext e
      obtain ⟨j,l⟩ := (p.pattern s).match_of_both i b n
      obtain ⟨a,g,v,y,z⟩ := l
      have m := edge ind r h (i := i) (j := j)
        ⟨a,fun e => g (congrArg Subtype.val e),v,y,Subtype.ext z⟩
      have o : u j = true := by simpa [t] using (h.colors m).symm
      refine ⟨j,o,?_⟩
      simp only [w,select,o,↓reduceIte]
      exact (p.pattern s).same ⟨a,g,v,y,z⟩
    · exact ⟨i,t,by simp only [w,select,t,↓reduceIte];rfl⟩
  obtain ⟨k,e,v⟩ := a
  obtain ⟨f,b,z⟩ := one k
  refine ⟨f,v.symm ▸ b,fun j => ?_⟩
  by_cases m : D L B c j = 0
  · rw [m,map_zero]
  obtain ⟨l,o,g⟩ := loc j m
  exact read_zero g f (z l (by intro a; subst l; simp [e] at o))

end Mettapedia.Combinatorics.WitnessRigidity.Chord
