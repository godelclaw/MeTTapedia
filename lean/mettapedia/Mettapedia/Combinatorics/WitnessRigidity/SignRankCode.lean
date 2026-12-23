import Mettapedia.Combinatorics.WitnessRigidity.SignRankOrient

/-!
# All nonzero differences of the two models separate verdicts
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SignRank
open scoped Classical
open Finset Module Cross Cross.Ternary Turn Chord Mettapedia.Combinatorics.WitnessRigidity.NormalSpace Twins Detach
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {S : Finset I} {s : I → F} {i j : I}

abbrev Code (S : Finset I) := (I → F) × (↥S → F)

def atSite (S : Finset I) (w : Code S) (i : I) : Letter :=
  (w.1 i, if h : i ∈ S then w.2 ⟨i,h⟩ else 0)

def coords (z : Letter) : Letter := (z.1+z.2,z.1)

def symbol (b : Bool) (s : F) (z : Letter) : Letter :=
  if b then fan s (coords z) else (arc s (coords z),0)

def encode (S : Finset I) (s : I → F) (x : Word I) : Code S :=
  (fun i => (symbol (decide (i ∈ S)) (s i) (x i)).1,
   fun i => (symbol true (s i) (x i)).2)

def allowed (z : Letter) : Prop := z ≠ (1,2) ∧ z ≠ (2,1)

instance (z : Letter) : Decidable (allowed z) := by unfold allowed; infer_instance

theorem differences : ∀ (b : Bool) (s : F), (b = true → s ≠ 0) →
    ∀ w : Letter, (b = false → w.2 = 0) →
      ∃ x y, allowed x ∧ allowed y ∧ symbol b s x - symbol b s y = w := by
  decide +kernel

theorem opposed : ∀ (b : Bool) (s : F), (b = true → s ≠ 0) →
    ∀ w : Letter, (b = false → w.2 = 0) → w ≠ 0 →
      ∃ x y, allowed x ∧ ¬allowed y ∧
        (symbol b s x - symbol b s y = w ∨ symbol b s x - symbol b s y = -w) := by
  decide +kernel

theorem read_encode (S : Finset I) (s : I → F) (x : Word I) (i : I) :
    atSite S (encode S s x) i = symbol (decide (i ∈ S)) (s i) (x i) := by
  by_cases h : i ∈ S <;> simp [atSite,encode,h,symbol]

theorem ext_code {u v : Code S} (e : ∀ i, atSite S u i = atSite S v i) : u = v := by
  refine Prod.ext (funext fun i => congrArg Prod.fst (e i)) ?_
  funext i
  simpa [atSite,i.property] using congrArg Prod.snd (e i)

theorem read_sub (S : Finset I) (u v : Code S) (i : I) :
    atSite S (u-v) i = atSite S u i - atSite S v i := by
  by_cases h : i ∈ S <;> simp [atSite,h]

theorem realize (h : ∀ i ∈ S, s i ≠ 0) (w : Code S) (i : I) (x y : Letter)
    (a : allowed x) (t : ¬allowed y)
    (e : symbol (decide (i ∈ S)) (s i) x - symbol (decide (i ∈ S)) (s i) y = atSite S w i) :
    ∃ u v, legal u ∧ ¬legal v ∧ encode S s u - encode S s v = w := by
  have g (j : I) : ∃ a b, allowed a ∧ (j = i → ¬allowed b) ∧
      symbol (decide (j ∈ S)) (s j) a - symbol (decide (j ∈ S)) (s j) b = atSite S w j := by
    by_cases q : j = i
    · subst j
      exact ⟨x,y,a,fun _ => t,e⟩
    obtain ⟨u,v,b,_,r⟩ := differences (decide (j ∈ S)) (s j)
      (fun p => h j (of_decide_eq_true p)) (atSite S w j)
      (by intro p; simp [atSite,of_decide_eq_false p])
    exact ⟨u,v,b,fun b => (q b).elim,r⟩
  choose u v b f r using g
  refine ⟨u,v,b,fun l => f i rfl (l i),ext_code fun j => ?_⟩
  rw [read_sub,read_encode,read_encode,r]

theorem across (h : ∀ i ∈ S, s i ≠ 0) (w : Code S) (n : w ≠ 0) :
    ∃ x y, legal x ∧ ¬legal y ∧
      (encode S s x - encode S s y = w ∨ encode S s x - encode S s y = -w) := by
  obtain ⟨i,u⟩ : ∃ i, atSite S w i ≠ 0 := by
    by_contra! a
    apply n
    apply ext_code
    intro i
    rw [a]
    by_cases v : i ∈ S <;> simp [atSite,v] <;> rfl
  obtain ⟨x,y,a,t,e⟩ := opposed (decide (i ∈ S)) (s i)
    (fun p => h i (of_decide_eq_true p)) (atSite S w i)
    (by intro p; simp [atSite,of_decide_eq_false p]) u
  rcases e with e|e
  · obtain ⟨x,y,b,m,f⟩ := realize h w i x y a t e
    exact ⟨x,y,b,m,.inl f⟩
  have g : atSite S (-w) i = -atSite S w i := by
    by_cases v : i ∈ S <;> simp [atSite,v]
  obtain ⟨x,y,b,m,f⟩ := realize h (-w) i x y a t (e.trans g.symm)
  exact ⟨x,y,b,m,.inr f⟩

end Mettapedia.Combinatorics.WitnessRigidity.SignRank
