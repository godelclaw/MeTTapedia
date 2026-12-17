import Mettapedia.Combinatorics.WitnessRigidity.PriorityPotential

/-!
# Signed constraints defined by equations over several fields

A failed constraint needs one certificate over one field.
The choice of field can depend on the assignment. Signed
substitutions preserve this condition.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Priority

variable {J : Type*} [Fintype J] [DecidableEq J] {a x y : Finset J}
  {D E : Set (Finset J)} {i j : Option J}
variable {T : Type*} [Fintype T] {K : T → Type*} [∀ t, Field (K t)]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ι → Prop}
  {Q : Finset J → Prop} {p : Finset J → Finset ι}
  {I : Type*} [LinearOrder I] {S U : Finset I} {B : I → Finset J → Prop}

open Corner

def Mixed (K : T → Type*) [∀ t, Field (K t)] (P : Finset ι → Prop) :=
  ∀ x, ¬ P x → ∃ t, Separates (K t) {y | P y} x

omit [Fintype ι] in
theorem signed_all_fields (L : Type*) [Field L] (h : AffineBits F p) :
    AffineBits L p := by
  intro i
  obtain ⟨r,b,e⟩ := signed_iff.mp h i
  let v : Finset J → L := match r with
    | none => fun _ => 0
    | some j => bit L j
  have lf : LinearForm v := by
    unfold v
    cases r
    · exact LinearForm.const _
    exact LinearForm.bit L _
  have eq (z) : bit L i (p z) = if b then 1 - v z else v z := by
    specialize e z
    unfold v
    cases r with
    | none =>
      cases b <;> by_cases k : i ∈ p z <;> simp_all [bit,flip,read]
    | some j =>
      cases b <;> by_cases k : i ∈ p z <;> by_cases l : j ∈ z <;> simp_all [bit,flip,read]
  simp_rw [eq]
  cases b
  · exact lf
  exact (LinearForm.const _).sub lf

omit [Fintype T] in
theorem Mixed.minor (h : Mixed K P) (r : Minor P Q) : Mixed K Q := by
  obtain ⟨u,hu,e⟩ := r
  intro z b
  obtain ⟨t,L,g,ne,ok⟩ := h (u z) (fun p => b ((e z).mp p))
  exact ⟨t,_,g.comp (signed_all_fields (K t) hu),ne,fun y hy => ok _ ((e y).mpr hy)⟩

omit [Fintype T] in
theorem Mixed.no_nand (h : Mixed K P) (r : Minor P (Nand (0 : Fin 2) 1)) : False := by
  obtain ⟨t,L,⟨a,b,e⟩,ne,z⟩ := h.minor r {0,1} (by simp [Nand])
  have eq : L {0,1} = L {0} + L {1} - L ∅ := by simp [e]; ring
  exact ne (by rw [eq,z {0} (by simp [Nand]),z {1} (by simp [Nand]),z ∅ (by simp [Nand])]; simp)

def Explained (K : T → Type*) [∀ t, Field (K t)] (B : I → Finset J → Prop) (S : Finset I) :=
  ∀ i ∈ S, Mixed K (fun x => ¬ B i x)

omit [Fintype T] [LinearOrder I] in
theorem Mixed.explains (h : Mixed K P) (b : Instances P B S) :
    Explained K B S := fun i hi => h.minor (b i hi)

theorem Explained.chain (h : Explained K B S) (c : Chain B D S)
    (good : a ∈ solutions B D S) :
    S.card + Fintype.card T + reserve T a D ≤ totalRank K D := by
  induction S using Finset.strongInductionOn generalizing D with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · simpa using totalRank_min K good.1
    let i := S.min' ne
    have mem : i ∈ S := S.min'_mem ne
    obtain ⟨x,hx,b,_⟩ := c i mem
    let E := {y | y ∈ D ∧ ¬ B i y}
    have rest : Chain B E (S.erase i) := by
      intro j hj
      obtain ⟨ne',m⟩ := mem_erase.mp hj
      obtain ⟨y,hy,f,prev⟩ := c j m
      have l : i < j := lt_of_le_of_ne (S.min'_le j m) ne'.symm
      exact ⟨y,⟨hy,prev i mem l⟩,f,fun k hk => prev k (mem_erase.mp hk).2⟩
    have prev := ih _ (erase_ssubset mem)
      (fun j hj => h j (mem_erase.mp hj).2) rest
      ⟨⟨good.1,good.2 i mem⟩,fun j hj => good.2 j (mem_erase.mp hj).2⟩
    obtain ⟨t,L,g,f,z⟩ := h i mem x (not_not.mpr b)
    have s : ∃ t, Separates (K t) E x :=
      ⟨t,L,g,f,fun y hy => z y hy.2⟩
    have step := totalRank_strict a (show E ⊆ D from fun y hy => hy.1) hx s
    have := card_erase_add_one mem
    omega

def mixedSize (r n : ℕ) := r * n - (r - 1) * Nat.clog 2 (n+1)

theorem Explained.sat (h : Explained K B S) (c : Chain B Set.univ S)
    (good : (solutions B Set.univ S).Nonempty) :
    S.card ≤ mixedSize (Fintype.card T) (Fintype.card J) := by
  obtain ⟨a,ok⟩ := good
  have b := h.chain c ok
  rw [reserve,levels_univ,totalRank_univ,mul_add,mul_one] at b
  unfold mixedSize
  omega

theorem Explained.bound (h : Explained K B S) (c : Chain B Set.univ S) :
    S.card ≤ mixedSize (Fintype.card T) (Fintype.card J) + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | ne
  · simp
  let i := S.max' ne
  have mem : i ∈ S := S.max'_mem ne
  obtain ⟨x,hx,_,e⟩ := c _ mem
  have rest : Chain B Set.univ (S.erase i) := by
    intro j hj
    obtain ⟨y,hy,b,g⟩ := c j (mem_erase.mp hj).2
    exact ⟨y,hy,b,fun t ht => g t (mem_erase.mp ht).2⟩
  have sat : (solutions B Set.univ (S.erase i)).Nonempty := by
    refine ⟨x,hx,fun j hj => ?_⟩
    obtain ⟨a,m⟩ := mem_erase.mp hj
    exact e j m ((S.le_max' j m).lt_of_ne a)
  have ex : Explained K B (S.erase i) := fun j hj => h j (mem_erase.mp hj).2
  have := ex.sat rest sat
  rw [← card_erase_add_one mem]
  omega

theorem Explained.upper (h : Explained K B S) (k : ℕ) {sat : Bool}
    (promise : sat = true → (solutions B Set.univ S).Nonempty) :
    (core B Set.univ k S).card ≤
      k * (mixedSize (Fintype.card T) (Fintype.card J) + (!sat).toNat) := by
  apply chain_bound
  intro U sub c
  have e : Explained K B U := fun i m => h i (sub m)
  cases sat
  · exact e.bound c
  obtain ⟨x,hx,g⟩ := promise rfl
  exact e.sat c ⟨x,hx,fun i hi => g i (sub hi)⟩

end Priority

end Mettapedia.Combinatorics.WitnessRigidity
