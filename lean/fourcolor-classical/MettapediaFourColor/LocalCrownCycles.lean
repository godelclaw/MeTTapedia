import MettapediaFourColor.LocalCrown
import MettapediaFourColor.LocalCoverCut

/-!
# A perfect one-factorization of the base map

The complement of each of the three matchings is a Hamiltonian
cycle. Every edge occurs on two cycles. If the total cut has size at
most five, one cycle exits the selected side exactly once, unless the
side or its complement is empty.

The columns encode permutations in base 100, entry zero at the right.
The local equations check the three orders against the rotation table.
-/
namespace FourColor.Augment.Local.Crown
open SimpleGraph Cover
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

private def pick (a b c : ℕ) (j : Fin 3) (x : X) : X :=
  let column := if j = 0 then a else if j = 1 then b else c
  ⟨column / 100^x.val % 100 % 38,Nat.mod_lt _ (by decide)⟩

def cycleAt : Fin 3 → X → X := pick
  309162417253236313023150807020612051119202821131422293537343327261810040100
  308151609040105111810172431363735302322292128343332252627192012061314070200
  206132129353031241615232214070803090410172526181119273332363734282012050100

def indexAt : Fin 3 → X → X := pick
  930100807312928111606053234271215171804333526131421190336252422200237230100
  2223211413122420171509101125191816070828263435030406292733360205303237013100
  708320610093031330511151629262534041214172827243503131820222336021921370100

def chord : Fin 3 → X → X := pick
  3637302832332435213419252631222329122711101516070620181704031413010908000502
  3432293727363031352033181716151413281126252423222105190403070802121009060001
  3531373334253623222126273217302928192010240908131406051816150212110100070403

theorem table_inv : ∀ j x, indexAt j (cycleAt j x) = x ∧ cycleAt j (indexAt j x) = x :=
  by decide +kernel

def order (j : Fin 3) : Equiv.Perm X :=
  ⟨cycleAt j,indexAt j,fun x => (table_inv _ x).1,fun x => (table_inv _ x).2⟩

def suc (j : Fin 3) (x : X) := cycleAt j (indexAt j x + 1)
def pre (j : Fin 3) (x : X) := cycleAt j (indexAt j x - 1)

theorem reverse_step : ∀ j x, pre j (suc j x) = x ∧ suc j (pre j x) = x := by decide +kernel

private def stars (f h k : X → X) :=
  ∀ x, f x ≠ h x ∧ f x ≠ k x ∧ h x ≠ k x ∧
    near x (f x) ∧ near x (h x) ∧ near x (k x) ∧
    ∀ j, port x j = f x ∨ port x j = h x ∨ port x j = k x
private instance (f h k : X → X) : Decidable (stars f h k) := by
  unfold stars
  infer_instance

private theorem matching_partition : stars (chord 0) (chord 1) (chord 2) := by decide +kernel

private theorem ring_partition : ∀ j, stars (suc j) (pre j) (chord j) := by decide +kernel

def exits (S : Finset X) (f : X → X) := S.filter fun x => f x ∉ S

theorem exit {S : Finset X} {f : X → X} {x : X} :
    x ∈ exits S f ↔ x ∈ S ∧ f x ∉ S := Finset.mem_filter

private def batch (S : Finset X) (f : X → X) := (exits S f).image fun x => (x,f x)

private theorem paid (S : Finset X) (f : X → X) : (batch S f).card = (exits S f).card :=
  Finset.card_image_of_injOn fun _ _ _ _ h => (Prod.mk.inj h).1

private theorem apart (S : Finset X) {f h : X → X} (n : ∀ x, f x ≠ h x) :
    Disjoint (batch S f) (batch S h) := by
  apply Finset.disjoint_left.mpr
  intro _ a b
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨y,_,e⟩ := Finset.mem_image.mp b
  obtain ⟨rfl,d⟩ := Prod.mk.inj e
  exact n _ d.symm

private theorem partition (S : Finset X) {f h k : X → X} (b : stars f h k) :
    (Cover.border near S).card = (exits S f).card + (exits S h).card + (exits S k).card := by
  have eq : Cover.border near S = batch S f ∪ batch S h ∪ batch S k := by
    ext ⟨x,y⟩
    have r (g : X → X) : (x,y) ∈ batch S g ↔ y = g x ∧ x ∈ S ∧ y ∉ S := by
      simp only [batch,Finset.mem_image,Prod.mk.injEq,exit]
      grind
    rw [Finset.mem_union,Finset.mem_union,mem_border,r,r,r]
    obtain ⟨_,_,_,a,c,d,e⟩ := b x
    constructor
    · rintro ⟨m,n,t⟩
      rcases t with rfl|rfl|rfl
      · specialize e 0; tauto
      · specialize e 1; tauto
      · specialize e 2; tauto
    rintro ((⟨rfl,m,n⟩|⟨rfl,m,n⟩)|⟨rfl,m,n⟩)
    · exact ⟨m,n,a⟩
    · exact ⟨m,n,c⟩
    exact ⟨m,n,d⟩
  rw [eq,Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨apart S (fun x => (b x).2.1),apart S (fun x => (b x).2.2.1)⟩),
    Finset.card_union_of_disjoint (apart S (fun x => (b x).1)),paid,paid,paid]

theorem balance (S : Finset X) (j : Fin 3) : (exits S (suc j)).card = (exits S (pre j)).card := by
  have eq : (S.filter fun x => suc j x ∈ S).card = (S.filter fun x => pre j x ∈ S).card := by
    refine Finset.card_bij (fun i _ => suc j i) ?_ ?_ ?_
    · intro i h
      obtain ⟨a,b⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨b,by rwa [(reverse_step j i).1]⟩
    · intro i _ k _ h
      exact (reverse_step j i).1.symm.trans ((congrArg (pre j) h).trans (reverse_step j k).1)
    intro i h
    obtain ⟨a,b⟩ := Finset.mem_filter.mp h
    exact ⟨pre j i,Finset.mem_filter.mpr ⟨b,by rwa [(reverse_step j i).2]⟩,(reverse_step j i).2⟩
  have := Finset.card_filter_add_card_filter_not (s := S) (fun x => suc j x ∈ S)
  have := Finset.card_filter_add_card_filter_not (s := S) (fun x => pre j x ∈ S)
  unfold exits
  omega

theorem cycle_cost (S : Finset X) (j : Fin 3) :
    (Cover.border near S).card = 2 * (exits S (suc j)).card + (exits S (chord j)).card := by
  rw [partition S (ring_partition j),← balance,two_mul]

theorem three_cost (S : Finset X) :
    (Cover.border near S).card = (exits S (suc 0)).card + (exits S (suc 1)).card +
      (exits S (suc 2)).card := by
  have := partition S matching_partition
  have := cycle_cost S 0
  have := cycle_cost S 1
  have := cycle_cost S 2
  omega

end FourColor.Augment.Local.Crown
