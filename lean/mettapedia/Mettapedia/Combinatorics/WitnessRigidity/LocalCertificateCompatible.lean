import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateAllTrees
import Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateBlocks

/-!
# Precisely the fully read blocks constrain which votes remain possible
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
namespace Blocks
open Cylinder
variable {J : Type*} [Fintype J]

theorem parity_onto (x : Option J → Bool) : ∃ b s, Parity.output b s = x := by
  let s := univ.filter (fun j => x (some j) = true)
  have he : ∃ b, Parity.output b s none = x none := by
    rcases Nat.mod_two_eq_zero_or_one s.card with h|h <;>
      cases hx : x none <;> simp [Parity.output,h]
  obtain ⟨b,hb⟩ := he
  refine ⟨b,s,?_⟩
  funext j
  cases j
  · exact hb
  simp [s,Parity.output]

variable {I : Type*} [Fintype I]

def complete (s : Finset (I × Option J)) := univ.filter (fun i => ∀ j, (i,j) ∈ s)

theorem complete_le (s : Finset (I × Option J)) :
    (complete s).card * (Fintype.card J + 1) ≤ s.card := by
  have he : complete s ×ˢ (univ : Finset (Option J)) ⊆ s := by
    rintro ⟨i,j⟩ h
    exact (mem_filter.mp (mem_product.mp h).1).2 j
  simpa using card_le_card he

theorem can_change (s : Finset (I × Option J)) (z w : (I → Bool)) (r : I → Finset J)
    (h : ∀ i ∈ complete s, w i = z i) :
    ∃ t : I → Finset J, ∀ k ∈ s, Blocks.encode z r k = Blocks.encode w t k := by
  have he (i : I) : ∃ t : Finset J, ∀ j, (i,j) ∈ s →
      Parity.output (z i) (r i) j = Parity.output (w i) t j := by
    by_cases hi : i ∈ complete s
    · exact ⟨r i,fun _ _ => by rw [h i hi]⟩
    simp [complete] at hi
    obtain ⟨j,hj⟩ := hi
    obtain ⟨e,he⟩ := Blocks.partner j (z i) (w i)
    exact ⟨e (r i),fun k hk =>
      congrFun (he (r i)) ⟨k,fun heq => hj (heq ▸ hk)⟩⟩
  choose t ht using he
  exact ⟨t,fun k hk => ht k.1 k.2 hk⟩

omit [Fintype I] in
theorem encode_onto (x : I × Option J → Bool) : ∃ r, Blocks.encode (Blocks.decode x) r = x := by
  choose v r h using fun i => parity_onto (fun j => x (i,j))
  have he : Blocks.encode v r = x := by
    funext p
    exact congrFun (h p.1) p.2
  exact ⟨r,by rw [← he,Blocks.inverse]⟩

theorem compatible (x : I × Option J → Bool) (s : Finset (I × Option J)) (v : (I → Bool)) :
    (∃ y, (∀ i ∈ s, x i = y i) ∧ Blocks.decode y = v) ↔
      ∀ a ∈ complete s, Blocks.decode x a = v a := by
  constructor
  · rintro ⟨y,h,rfl⟩ a ha
    have e : (fun j => x (a,j)) = (fun j => y (a,j)) :=
      funext fun j => h _ ((mem_filter.mp ha).2 j)
    rw [Blocks.decode,Blocks.decode,e]
  intro hv
  obtain ⟨r,hr⟩ := encode_onto x
  obtain ⟨t,ht⟩ := can_change s (Blocks.decode x) v r (fun i hi => (hv i hi).symm)
  rw [hr] at ht
  exact ⟨Blocks.encode v t,ht,Blocks.inverse v t⟩

theorem ready_iff {O : Type*} (R : (I → Bool) → O → Prop) (x : I × Option J → Bool)
    (s : Finset (I × Option J)) :
    Ready (R ∘ Blocks.decode) x s ↔ Ready R (Blocks.decode x) (complete s) := by
  constructor
  · rintro ⟨o,ho⟩
    refine ⟨o,?_⟩
    intro w hw
    obtain ⟨y,hy,rfl⟩ := (compatible x s w).mpr hw
    exact ho y hy
  rintro ⟨o,ho⟩
  exact ⟨o,fun y hy => ho _ ((compatible x s _).mp ⟨y,hy,rfl⟩)⟩

end Blocks

end Mettapedia.Combinatorics.WitnessRigidity.LocalCertificate
