import Mettapedia.Combinatorics.WitnessRigidity.TwinsPlane

/-!
# Readings supported on one matched block
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Twins
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord NormalSpace
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Form Y} {i j : I} {c : Word I}

variable [Fintype I]

theorem isolate {P : Submodule F Y} {a b : I → P} {u : I → Bool}
    {T : (I → F) →ₗ[F] I → F} (ind : LinearIndependent F (select u a b))
    (p : presentation u T a b) (h : Matching u T) (v : entry T i j ≠ 0)
    (x y : F) : ∃ f : Form Y, f (select u a b i : P) = x ∧ f (select u a b j : P) = y ∧
      focused (fun k => (a k : Y)) i j f ∧ focused (fun k => (b k : Y)) i j f := by
  obtain ⟨l,g⟩ := pick ind i
  obtain ⟨r,z⟩ := pick ind j
  let f := x • l + y • r
  have hd : i ≠ j := fun e => h.colors v (congrArg u e)
  have read (k) : f (select u a b k : P) = x*unit k i + y*unit k j := by
    simp [f,g,z]
  have first (k) (m : k ≠ i) (n : k ≠ j) : f (select u a b k : P) = 0 := by
    rw [read];simp [unit,m.symm,n.symm]
  have both (k) (m : k ≠ i) (n : k ≠ j) : f (a k) = 0 ∧ f (b k) = 0 := by
    have e := first k m n
    have t : f (select u b a k : P) = 0 := by
      have q := congrArg (fun w : P => f w) (p.column k)
      simp only [Submodule.coe_add,Submodule.coe_sum,Submodule.coe_smul_of_tower,
        map_add,map_sum,map_smul,Submodule.coe_zero,map_zero] at q
      suffices (∑ l, entry T l k * f (select u a b l : P)) = 0 by simpa [this] using q
      apply sum_eq_zero
      intro l _
      by_cases w : entry T l k = 0
      · rw [w,zero_mul]
      rw [first l (fun e => n (h.unique (h.swap (e ▸ w)) (h.swap v)))
        (fun e => m (h.unique (h.swap (e ▸ w)) v)),mul_zero]
    cases o : u k <;> simp only [select,o,Bool.false_eq_true,↓reduceIte] at t e <;>
      exact ⟨by assumption,by assumption⟩
  exact ⟨f,by rw [read];simp [unit,hd.symm],by rw [read];simp [unit,hd],
    fun k m n => (both k m n).1,fun k m n => (both k m n).2⟩

theorem anchors (p : Test d L B) (s : signs c) (h : Link (D L B c) i j) (x y : F) :
    ∃ f : Form Y, f (A L B c i) = x ∧ f (D L B c i) = y ∧
      focused (A L B c) i j f ∧ focused (D L B c) i j f := by
  obtain ⟨u,T,ind,r,k⟩ := rigidity d L B p.sep c s (p.cap c s)
  obtain ⟨n,d,e,v,o⟩ := h
  have l := edge ind r k (i := i) (j := j) ⟨n,fun a => d (congrArg Subtype.val a),
    e,v,Subtype.ext o⟩
  have a : A L B c i = A L B c j := (p.pattern s).same ⟨n,d,e,v,o⟩
  cases t : u i
  · have w : u j = true := by simpa [t] using (k.colors l).symm
    obtain ⟨f,g,z,h₁,h₂⟩ := isolate ind r k l y x
    simp only [select,t,w,Bool.false_eq_true,↓reduceIte] at g z
    exact ⟨f,by rw [a];exact z,g,h₁,h₂⟩
  have w : u j = false := by simpa [t] using (k.colors l).symm
  obtain ⟨f,g,z,h₁,h₂⟩ := isolate ind r k l x (e*y)
  simp only [select,t,w,Bool.false_eq_true,↓reduceIte] at g z
  change f (D L B c j) = e*y at z
  rw [o,map_smul,smul_eq_mul] at z
  exact ⟨f,g,mul_left_cancel₀ v z,h₁,h₂⟩

end Mettapedia.Combinatorics.WitnessRigidity.Twins
