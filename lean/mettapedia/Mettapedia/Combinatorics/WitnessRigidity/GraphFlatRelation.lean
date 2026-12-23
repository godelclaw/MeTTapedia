import Mettapedia.Combinatorics.WitnessRigidity.GraphFlatAlphabet

/-!
# The horizontal pairs compatible with a collision
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.GraphFlat
open scoped Classical
open Finset Module Cross Cross.Ternary
variable {I J Y : Type*} [AddCommGroup Y] [Module F Y]

abbrev Vec (I : Type*) := I → F
abbrev Pair (I : Type*) := Vec I × Vec I
abbrev Family (I J Y : Type*) [AddCommGroup Y] [Module F Y] :=
  Vec I → (Vec I × Vec J) →ₗ[F] Y

def Midpoint (M : Family I J Y) :=
  ∀ s t, (2 : F) • M (Pencil.middle s t) = M s + M t

def Kernel (M : Family I J Y) :=
  ∀ t y a, M t (y,a) = 0 → a = 0 ∧ ∀ i, t i = 0 → y i = 0

def obs (P : Vec I → Y) (M : Family I J Y) (t : Vec I) (y : Vec I) (a : Vec J) :=
  P t + M t (y,a)

variable {P : Vec I → Y} {M : Family I J Y} {s t : Vec I}

theorem repeated (h : Midpoint M) {y z u w : Vec I} {a b c d : Vec J}
    (l : obs P M s y a = obs P M t z b)
    (r : obs P M s u c = obs P M t w d)
    (e : y + z = u + w) (g : a+b = c+d) :
    M (Pencil.middle s t) (y-u,a-c) = 0 := by
  have x : (y-u,a-c) = (w-z,d-b) := Prod.ext (by
    change y-u = w-z
    linear_combination (norm := abel) e) (by
    change a-c = d-b
    linear_combination (norm := abel) g)
  have f : (2 : F) • M (Pencil.middle s t) (y-u,a-c) = 0 := by
    rw [← LinearMap.smul_apply,h,LinearMap.add_apply]
    have m : (y-u,a-c) = (y,a)-(u,c) := rfl
    have n : (w-z,d-b) = (w,d)-(z,b) := rfl
    rw [m,map_sub,← m,x,n,map_sub]
    unfold obs at l r
    linear_combination (norm := abel) l - r
  exact (smul_eq_zero.mp f).resolve_left (by decide)

variable [Fintype J] [DecidableEq J]

def relation (P : Vec I → Y) (M : Family I J Y) (s t v : Vec I) :=
  univ.filter (fun p : Pair J => ∃ y z, y+z = v ∧ obs P M s y p.1 = obs P M t z p.2)

variable {v : Vec I}

theorem closed (P : Vec I → Y) (M : Family I J Y) (s t v : Vec I) :
    Closed F (relation P M s t v) := by
  rintro ⟨x,u⟩ hx ⟨a,b⟩ ha ⟨c,d⟩ hc k
  obtain ⟨i,j,e,r⟩ := (mem_filter.mp hx).2
  obtain ⟨l,m,f,q⟩ := (mem_filter.mp ha).2
  obtain ⟨n,o,g,p⟩ := (mem_filter.mp hc).2
  apply mem_filter.mpr
  refine ⟨mem_univ _, i + k • (l-n),j + k • (m-o),?_,?_⟩
  · rw [add_add_add_comm,← smul_add,sub_add_sub_comm,e,f,g,sub_self,smul_zero,add_zero]
  change P s + M s ((i,x) + k • ((l,a) - (n,c))) =
    P t + M t ((j,u) + k • ((m,b) - (o,d)))
  simp only [map_add,map_smul,map_sub]
  change P s + M s (i,x) = P t + M t (j,u) at r
  change P s + M s (l,a) = P t + M t (m,b) at q
  change P s + M s (n,c) = P t + M t (o,d) at p
  have h : M s (l,a) - M s (n,c) = M t (m,b) - M t (o,d) := by
    linear_combination (norm := abel) q - p
  rw [h,← add_assoc,← add_assoc,r]

theorem relation_size (P : Vec I → Y) (h : Midpoint M) (g : Kernel M) (s t v : Vec I) :
    #(relation P M s t v) ≤ Fintype.card F ^ Fintype.card J := by
  rw [← Fintype.card_fun,← card_univ]
  apply card_le_card_of_injOn (fun p => p.1 + p.2) (fun _ _ => mem_univ _)
  rintro ⟨a,b⟩ hp ⟨c,d⟩ hq e
  obtain ⟨y,z,k,l⟩ := (mem_filter.mp hp).2
  obtain ⟨u,w,m,r⟩ := (mem_filter.mp hq).2
  have j : a = c := sub_eq_zero.mp (g _ _ _ (repeated h l r (k.trans m.symm) e)).1
  change a+b = c+d at e
  rw [j] at e
  exact Prod.ext j (add_left_cancel e)

end Mettapedia.Combinatorics.WitnessRigidity.GraphFlat
